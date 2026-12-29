#!/usr/bin/env python3
"""Compile the local Lean import graph, check the interface, and replay the kernel.
Requires only Python 3.9+, the locked Lean binary, and built external packages.
The default creates a new build. Explicit resume reuses only matching objects.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
FLAGS = ['-j2', '--tstack=16384', '-DautoImplicit=false', '-DwarningAsError=true']
LOCK = json.loads((ROOT / 'dependency-lock.json').read_text())
IMPORT = re.compile(r'^import ([A-Za-z0-9_.]+)$', re.M)
ENTRY = 'KacLandau'


def ensure(b, msg):
    if not b:
        raise SystemExit(msg)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(2 ** 20), b''):
            h.update(chunk)
    return h.hexdigest()


def save(path, data):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + '\n')
    tmp.replace(path)


def read(*argv):
    return subprocess.check_output(argv, cwd=ROOT, text=True).strip()


def runtime(args):
    lean = str(args.lean)
    version = read(lean, '--version')
    ensure(read(lean, '--githash') == LOCK['lean'] and LOCK['lean_version'] in version,
           'Incorrect Lean version: ' + version)
    prefix = Path(read(lean, '--print-prefix'))
    lean = prefix / 'bin/lean'
    ensure(read(lean, '--githash') == LOCK['lean'], 'Toolchain resolution changed')
    expected = LOCK['packages']
    packages = args.packages.resolve()
    mathlib = args.mathlib.resolve() if args.mathlib else packages / 'mathlib'
    for root in [ROOT, mathlib]:
        ensure((root / 'lean-toolchain').read_text().strip() ==
               'leanprover/lean4:v' + LOCK['lean_version'], 'Toolchain pin mismatch')
        pins = {a['name']: a['rev'] for a in json.loads((root / 'lake-manifest.json').read_text())['packages']}
        ensure(pins == {k:v for k,v in expected.items() if root == ROOT or k != 'mathlib'},
               'Package revisions differ from dependency-lock.json')
    ensure(('rev = "' + expected['mathlib'] + '"') in (ROOT / 'lakefile.toml').read_text(),
           'Unexpected Mathlib revision in lakefile.toml')
    paths = []
    if args.overlay:
        overlay = args.overlay.resolve()
        ensure((overlay / 'Mathlib').is_dir() and {p.name for p in overlay.iterdir()} == {'Mathlib'},
               'Overlay must contain Mathlib only')
        paths.append(overlay)
    facts = {'version': version, 'lean': LOCK['lean'], 'flags': FLAGS, 'packages': expected,
             'lean_binary_sha256': digest(lean), 'mathlib_overlay': bool(args.overlay)}
    for name,rev in expected.items():
        pack = mathlib if name == 'mathlib' else packages / name
        if name == 'mathlib' and args.archive:
            ensure(digest(args.archive) == LOCK['mathlib_archive_sha256'], 'Mathlib archive mismatch')
            count = 0
            with tarfile.open(args.archive) as archive:
                for e in archive:
                    if not e.isfile():
                        continue
                    prefix_name, _, rel = e.name.partition('/')
                    ensure(prefix_name == 'mathlib4-' + rev, 'Wrong archive revision')
                    if rel.endswith('.lean') or rel in ('lean-toolchain', 'lake-manifest.json'):
                        ensure((pack / rel).read_bytes() == archive.extractfile(e).read(),
                               'Mathlib source mismatch: ' + rel)
                        count += 1
            facts.update(archive_files=count, archive_sha256=LOCK['mathlib_archive_sha256'])
        else:
            ensure((pack / '.git').exists(), 'Missing git checkout for ' + name)
            ensure(read('git','-C',pack,'rev-parse','HEAD') == rev, 'Wrong revision for ' + name)
            ensure(not read('git','--no-optional-locks','-C',pack,'status','--porcelain',
                            '--untracked-files=no'), 'Modified tracked files in ' + name)
        lib = pack / '.lake/build/lib/lean'
        if lib.is_dir():
            paths.append(lib)
        else:
            ensure(name == 'Cli', 'Missing compiled library ' + str(lib))
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    env.update(LEAN_SYSROOT=str(prefix), PATH=str(prefix / 'bin') + os.pathsep + env['PATH'],
               LEAN_PATH=os.pathsep.join(map(str,paths)))
    return lean, env, facts


def graph(target):
    order, active, deps, imports = [], set(), {}, set()
    sources = {'.'.join(p.relative_to(ROOT).with_suffix('').parts): p
               for p in [ROOT / 'KacLandau.lean', *sorted((ROOT / 'KacLandau').rglob('*.lean'))]}

    def add(name):
        if name in deps:
            return
        ensure(name in sources and name not in active, 'Invalid local import: ' + name)
        active.add(name)
        local = []
        for imp in IMPORT.findall(sources[name].read_text()):
            if imp.startswith('Mathlib.'):
                imports.add(imp)
            else:
                add(imp)
                local.append(imp)
        deps[name] = local
        active.remove(name)
        order.append(name)

    add(target)
    if target == ENTRY:
        ensure(set(order) == set(sources), 'Unreachable sources: ' + str(set(sources)-set(order)))
    return sources, order, deps, sorted(imports)


def invoke(cmd, env, log):
    with log.open('w') as out:
        rc = subprocess.run(cmd, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT, env=env).returncode
    result = log.read_text()
    if rc or re.search(r'\b(?:warning|error):', result):
        print(result[-3000:], file=sys.stderr)
        raise SystemExit('Verification failed in ' + log.name)
    return result


def build(lean, env, facts, out, target, jobs):
    sources, order, deps, imports = graph(target)
    runenv = {**env, 'LEAN_PATH': str(out) + os.pathsep + env['LEAN_PATH']}
    ledger = out / 'build.json'
    old = json.loads(ledger.read_text()) if ledger.exists() else {}
    ensure(not old or old['runtime'] == facts, 'Resume requires the same external dependencies')
    records = old.get('modules', {})
    pending = dict.fromkeys(order)
    states, running = {}, {}
    (out / 'logs').mkdir(exist_ok=True)

    def compile_module(name):
        path = sources[name].relative_to(ROOT)
        obj = (out / path).with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = out / 'logs' / (name + '.txt')
        info = {'source': digest(sources[name]), 'imports': {n:states[n] for n in deps[name]}}
        last = records.get(name, {})
        if (obj.is_file() and log.is_file() and last ==
                {**info, 'object':digest(obj), 'log':digest(log)}):
            return last, 'cached'
        invoke([lean, *FLAGS, '-o', obj, path], runenv, log)
        ensure(info['source'] == digest(sources[name]), 'Source changed during compilation: ' + name)
        return {**info, 'object':digest(obj), 'log':digest(log)}, 'built'

    with ThreadPoolExecutor(jobs) as pool:
        while pending or running:
            for name in list(pending):
                if len(running) >= jobs:
                    break
                if all(dep in states for dep in deps[name]):
                    running[pool.submit(compile_module, name)] = name
                    del pending[name]
            ensure(running, 'Stalled import graph')
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                name = running.pop(task)
                record, action = task.result()
                records[name] = record
                states[name] = hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()
                save(ledger, {'runtime':facts, 'modules':records})
                print(f'{len(states)}/{len(order)} {action} {name}',flush=True)
    for n in order:
        ensure(records[n]['source'] == digest(sources[n]), 'Source changed: ' + n)
        ensure(records[n]['object'] == digest((out/sources[n].relative_to(ROOT)).with_suffix('.olean')),
               'Object changed: ' + n)
    return runenv, order, imports, records


REPORT = ROOT / 'audit'
SINGLE = ROOT / 'Standalone.lean'
CHECK = REPORT / 'Statements.lean'
FORBIDDEN = re.compile(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|'
                       r'extern|run_tac|run_elab|initialize|elab|macro|syntax|opaque)\b'
                       r'|^\s*partial\s+(?:def|instance)\b|^\s*#(?:eval|exit|reduce)\b', re.M)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def standalone(sources, order, imports):
    """Single source with the identical proofs, keeping per-file commands scoped."""
    chunks = ['\n'.join('import ' + n for n in imports),
              '/-! Kac’s program for the Landau equation (arXiv:2506.14309v2).\n'
              'Generated by python3 verify.py --export-only. Edit the original modules.\n'
              'The theorem signatures and examples are at the end. -/']
    for n in order:
        body = IMPORT.sub('', sources[n].read_text()).strip()
        if body:
            chunks.append('-- ' + n + '\nsection\n' + body + '\nend')
    chunks.append(IMPORT.sub('', CHECK.read_text()).strip())
    return '\n\n'.join(chunks) + '\n'


def check_sources(sources):
    for path in [*sources.values(), CHECK]:
        body = path.read_text()
        hit = FORBIDDEN.search(body)
        ensure(not hit, f'Source check failed in {path}: {hit}')
        for opt in re.findall(r'^\s*set_option\s+(.*)$', body, re.M):
            ensure(re.fullmatch(r'maxHeartbeats [1-9][0-9]* in', opt),
                   f'Unexpected option in {path}: {opt}')


def check_axioms(log, roots):
    items = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",log,re.M)
    ensure([n for n,_ in items] == roots, 'Missing or unexpected axiom report')
    for name, axioms in items:
        ensure({a.strip() for a in axioms.split(',')} <= ALLOWED, 'Unexpected axiom for ' + name)


def manifest(sources, include_single):
    extra = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'dependency-lock.json',
             'verify.py', 'audit/inputs.json', 'audit/Replay.lean', 'audit/Statements.lean']
    if include_single:
        extra.append('Standalone.lean')
    return {str(p.relative_to(ROOT)): digest(p) for p in [*sources.values(), *(ROOT/n for n in extra)]}


def check_report(require_single):
    path = REPORT/'verification.json'
    ensure(path.is_file(), 'No verification report. Run python3 verify.py --standalone')
    data = json.loads(path.read_text())
    single = data['standalone_checked']
    ensure(data['status'] == 'passed' and (single or not require_single), 'Incomplete report')
    sources, order, _, imports = graph(ENTRY)
    check_sources(sources)
    ensure(data['modules'] == len(order) and data['external_imports'] == imports,
           'Import graph does not match report')
    ensure(data['source_sha256'] == manifest(sources, single), 'Source or tool changed since verification')
    if single:
        ensure(SINGLE.read_text() == standalone(sources, order, imports), 'Stale standalone source')
    logs = ['statements.log', 'kernel.log', 'modules.txt', 'external.txt', 'roots.txt']
    if single:
        logs.append('standalone.log')
    ensure(data['log_sha256'] == {n: digest(REPORT/n) for n in logs}, 'Log hashes differ')
    if single:
        ensure((REPORT/'standalone.log').read_bytes() == (REPORT/'statements.log').read_bytes(),
               'Modular and standalone interfaces differ')
    facts = data['runtime']
    ensure(facts['packages'] == LOCK['packages'] and facts['lean'] == LOCK['lean']
           and facts['flags'] == FLAGS, 'Toolchain or flags differ')
    roots = re.findall(r'^#print axioms (KacLandau\.[\w.]+)$', CHECK.read_text(), re.M)
    for name, entries in [('roots', roots), ('modules', order), ('external', imports)]:
        ensure((REPORT/(name + '.txt')).read_text().splitlines() == entries, 'Inconsistent ' + name)
    ensure(data['roots'] == roots and roots, 'Wrong interface in report')
    for name in ['statements.log', 'standalone.log'] if single else ['statements.log']:
        check_axioms((REPORT/name).read_text(), roots)
    replay = (REPORT/'kernel.log').read_text()
    ensure(replay.endswith('KERNEL REPLAY PASSED\n') and replay.count('CLOSURE ') == 2
           and replay.strip().splitlines()[-4:] == data['kernel']
           and re.findall(r'^REPLAY ([\w.]+) ', replay, re.M) == order, 'Invalid replay record')
    print('Report and hashes match', len(order), 'modules and', len(roots), 'audited theorems.')
    print('This checked recorded evidence only. It did not rerun Lean.')


def audit(lean, env, runenv, order, imports, facts, records, out, single):
    sources, _, _, _ = graph(ENTRY)
    check_sources(sources)
    roots = re.findall(r'^#print axioms (KacLandau\.[\w.]+)$', CHECK.read_text(), re.M)
    ensure(roots and len(set(roots)) == len(roots), 'Missing or repeated audit root')
    for name, xs in [('modules', order), ('external', imports), ('roots', roots)]:
        (out/(name + '.txt')).write_text('\n'.join(xs) + '\n')
    print('Checking theorem signatures in a fresh import', flush=True)
    statements = invoke([lean, *FLAGS, 'audit/Statements.lean'], runenv, out/'statements.log')
    check_axioms(statements, roots)
    print('Replaying all project declarations in the kernel', flush=True)
    replay = invoke([lean, *FLAGS, '--run', 'audit/Replay.lean', out], env, out/'kernel.log')
    ensure(replay.endswith('KERNEL REPLAY PASSED\n') and replay.count('CLOSURE ') == 2,
           'Incomplete kernel replay')
    ensure(re.findall(r'^REPLAY ([\w.]+) ', replay, re.M) == order, 'Replay order mismatch')
    logs = ['statements.log','kernel.log','modules.txt','external.txt','roots.txt']
    if single:
        ensure(SINGLE.read_text() == standalone(sources, order, imports),
               'Refresh Standalone.lean with python3 verify.py --export-only')
        print('Checking the standalone file using external libraries only', flush=True)
        printed = invoke([lean, *FLAGS, SINGLE.name], env, out/'standalone.log')
        check_axioms(printed, roots)
        ensure(printed == statements, 'Modular and standalone interfaces differ')
        logs.append('standalone.log')
    for n in order:
        ensure(records[n]['source'] == digest(sources[n]), 'Source changed: ' + n)
    report = {'status': 'passed', 'runtime': facts, 'roots': roots, 'external_imports': imports,
              'source_lines': sum(len(p.read_text().splitlines()) for p in sources.values()),
              'standalone_checked': single, 'modules':len(order),
              'kernel':replay.strip().splitlines()[-4:],
              'source_sha256':manifest(sources, single),
              'log_sha256':{n:digest(out/n) for n in logs}}
    for name in logs:
        shutil.copyfile(out/name, REPORT/name)
    save(REPORT/'verification.json', report)
    print('\n'.join(report['kernel']))
    print('Wrote audit/verification.json')
    check_report(single)



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--lean', help='Lean executable, by default the one on PATH')
    parser.add_argument('--packages', type=Path, default=ROOT / '.lake/packages')
    parser.add_argument('--mathlib', type=Path)
    parser.add_argument('--archive', type=Path, help='locked Mathlib archive if not a git checkout')
    parser.add_argument('--overlay', type=Path, help='optional matching prebuilt Mathlib')
    parser.add_argument('--resume', type=Path)
    parser.add_argument('--target', default=ENTRY, help='compile a subgraph only')
    parser.add_argument('--export-only', action='store_true', help='regenerate Standalone.lean')
    parser.add_argument('--standalone', action='store_true', help='also compile Standalone.lean')
    parser.add_argument('--check-report', action='store_true',
                        help='compare recorded hashes, outputs and graph without rerunning Lean')
    args = parser.parse_args()
    if args.check_report:
        check_report(args.standalone)
        return
    if args.export_only:
        sources, order, _, imports = graph(ENTRY)
        check_sources(sources)
        SINGLE.write_text(standalone(sources, order, imports))
        print('Exported', SINGLE.name)
        return
    if args.lean is None:
        args.lean = shutil.which('lean') or ROOT/'.work/toolchain/bin/lean'
        ensure(Path(args.lean).is_file(), 'Lean not found. Install the pinned toolchain or use --lean')
    if args.archive is None and args.mathlib is None:
        local_archive = ROOT/'.work/mathlib.tar.gz'
        if not (args.packages/'mathlib/.git').exists() and local_archive.is_file():
            args.archive = local_archive
    ensure(args.jobs >= 1, 'jobs must be positive')
    if args.resume:
        out = args.resume.resolve()
        ensure((out / 'build.json').is_file() and out.name.startswith('verify-'),
               'Supply a build directory from this verifier')
    else:
        (ROOT / '.work').mkdir(exist_ok=True)
        out = Path(tempfile.mkdtemp(prefix='verify-', dir=ROOT / '.work'))
    print('Build directory:', out, flush=True)
    lean, env, facts = runtime(args)
    runenv, order, imports, records = build(lean, env, facts, out, args.target, args.jobs)
    if args.target == ENTRY:
        audit(lean, env, runenv, order, imports, facts, records, out, args.standalone)
    else:
        print('Subgraph compiled. Run without --target for the full audit.')


if __name__ == '__main__':
    main()
