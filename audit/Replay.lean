-- Adapted for dotted module paths from the workspace verification utility
-- arxiv-2611.19370-reference-wip/audit/Replay.lean.
import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.Path

/-! Local verification utility. This file is never imported by the
mathematical development. Only Lean and the locked external dependencies
are imported into the initial environment. Each project module is then
submitted to the kernel in the order specified by the dependency graph. -/

open Lean

namespace KacAudit

def readList (file : System.FilePath) : IO (Array Name) := do
  return (((← IO.FS.readFile file).splitOn "\n").filter (· != "")).toArray.map String.toName

def axiomCheck (env : Kernel.Environment) (roots : Array Name) (locals : Std.HashSet Name)
    (extra : Array Name := #[]) :
    IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut found : NameSet := {}
  let mut pending := roots ++ extra
  let mut project := 0
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if locals.contains name then project := project + 1
    let some ci := env.find? name | throw (IO.userError s!"missing constant {name}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"non-kernel dependency {name}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw (IO.userError s!"unexpected axiom {name}")
      found := found.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  IO.println s!"CLOSURE roots={roots.size} local={project} total={seen.size} axioms={found.toList}"

/-- Independent modules can generate an equation or congruence theorem
of the same name. Lean permits these duplicates if their types agree.
Also check each second proof in a temporary extension under a fresh name.
Only the original declaration is visible to subsequent modules. -/
def checkRepeat (env : Kernel.Environment) (t : TheoremVal) (i : Nat) : IO Unit := do
  let name := Name.num `KacAudit.repeated i
  let copy : TheoremVal := {t with name, all := [name]}
  match env.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none) with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"repeat {t.name}: {← (e.toMessageData {}).toString}")

/-- Follow the project dependencies of a proof. External
libraries were loaded before the project, so no path through an external
declaration can lead back to a project theorem. -/
def reachable (env : Kernel.Environment) (locals : Std.HashSet Name) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw (IO.userError s!"missing constant {name}")
    for dep in ci.getUsedConstantsAsSet do
      if locals.contains dep && !seen.contains dep then pending := pending.push dep
  return seen

def checkAppendix (env : Kernel.Environment) (locals : Std.HashSet Name) (root : Name) :
    IO Unit := do
  let seen ← reachable env locals root
  for name in [`KacLandau.Parabolic.Interior.EquilibriumEq.gradient,
      `KacLandau.Parabolic.Interior.EquilibriumEq.bootstrap,
      `KacLandau.Parabolic.Interior.spatial_orders,
      `KacLandau.Parabolic.Interior.precise_smooth,
      `KacLandau.Parabolic.Interior.initial_generator,
      `KacLandau.Parabolic.Interior.initial_gradient,
      `KacLandau.Appendix.enhanced_gaussian] do
    unless seen.contains name do throw (IO.userError s!"missing spatial proof {name} in {root}")
  if root == `KacLandau.Appendix.product_classical then
    for name in [`KacLandau.Appendix.classical_continuum_limit,
        `KacLandau.IntegratedWeak.jointFisher_antitone_exchangeable,
        `KacLandau.JointFisher.Recovery.upper_approximation,
        `KacLandau.JointFisher.Recovery.Flow.fisher_le,
        `KacLandau.JointFisher.Angular.Full.spectral,
        `KacLandau.JointFisher.Angular.Full.coercive,
        `KacLandau.JointFisher.Angular.Full.soft_frequency,
        `KacLandau.JointFisher.Angular.Full.soft_flow,
        `KacLandau.IntegratedWeak.unique_master] do
      unless seen.contains name do throw (IO.userError s!"missing Fisher step {name} in {root}")
  IO.println s!"APPENDIX {root} local={seen.size} spatial-regularity=yes"

def checkHierarchy (env : Kernel.Environment) (locals : Std.HashSet Name) (root : Name) :
    IO Unit := do
  let seen ← reachable env locals root
  for name in [`KacLandau.Duality.concentration, `KacLandau.Duality.variance_limit,
      `KacLandau.Hierarchy.realized_profile, `KacLandau.Hierarchy.hierarchy_integrals] do
    if seen.contains name then throw (IO.userError s!"unexpected hierarchy dependency {name} in {root}")
  if [`KacLandau.Hierarchy.Exchange.Physical.Direct.projected,
      `KacLandau.Hierarchy.Exchange.Physical.Direct.unique,
      `KacLandau.Hierarchy.Exchange.Identify.extracted,
      `KacLandau.Hierarchy.Exchange.Identify.representative,
      `KacLandau.Article.proposition_2_3_hierarchy,
      `KacLandau.Article.theorem_1_1_hierarchy].contains root then
    for name in [`KacLandau.Hierarchy.Exchange.Physical.Distributional.positive_levels,
        `KacLandau.Hierarchy.Exchange.Physical.Distributional.unique,
        `KacLandau.Hierarchy.Exchange.Physical.Distributional.differential,
        `KacLandau.Hierarchy.Exchange.LinearSystem.unique,
        `KacLandau.Hierarchy.Exchange.uniqueness,
        `KacLandau.Hierarchy.Exchange.Distribution.tail,
        `KacLandau.Duality.along_start, `KacLandau.Duality.expect_difference] do
      if seen.contains name then throw (IO.userError s!"unexpected alternate proof {name} in {root}")
    if root != `KacLandau.Hierarchy.Exchange.Physical.Direct.projected && root != `KacLandau.Hierarchy.Exchange.Physical.Direct.unique then
      for name in [`KacLandau.Hierarchy.Bridge.spatial_identity,
          `KacLandau.Hierarchy.finite_hierarchy, `KacLandau.Hierarchy.Bridge.ramp_convergence,
          `KacLandau.Hierarchy.Exchange.Identify.symmetric,
          `KacLandau.Hierarchy.Exchange.Identify.identified,
          `KacLandau.Hierarchy.Exchange.Physical.ProductEquation.distributional,
          `KacLandau.Hierarchy.Exchange.Identify.scalar_ramps] do
        unless seen.contains name do throw (IO.userError s!"missing identification step {name} in {root}")
    if root == `KacLandau.Hierarchy.Exchange.Identify.extracted then
      for name in [`KacLandau.Hierarchy.Bridge.measurable_energy_uniqueness,
          `KacLandau.Hierarchy.Exchange.Physical.Direct.differential] do
        if seen.contains name then throw (IO.userError s!"premature use of {name} in {root}")
      IO.println s!"HIERARCHY {root} local={seen.size} identified=yes uniqueness=no concentration=no"
      return
    for name in [`KacLandau.Hierarchy.Exchange.Physical.Direct.cancel,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.young,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.slot_sign,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.weak_sign,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.balance,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.heat_bound,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.adjusted_limit,
        `KacLandau.Hierarchy.Exchange.Physical.Direct.differential,
        `KacLandau.Hierarchy.Bridge.Moll.Local.identity] do
      unless seen.contains name do throw (IO.userError s!"missing gradient step {name} in {root}")
    if root == `KacLandau.Hierarchy.Exchange.Physical.Direct.projected then
      if seen.contains `KacLandau.Hierarchy.Bridge.measurable_energy_uniqueness then
        throw (IO.userError "projection estimate depends on uniqueness")
    else
      unless seen.contains `KacLandau.Hierarchy.Bridge.measurable_energy_uniqueness do
        throw (IO.userError s!"missing energy uniqueness in {root}")
    if [`KacLandau.Hierarchy.Exchange.Physical.Direct.projected, `KacLandau.Hierarchy.Exchange.Identify.representative,
        `KacLandau.Article.theorem_1_1_hierarchy].contains root then
      unless seen.contains `KacLandau.Hierarchy.Bridge.Exhaustive.differential_limit do
        throw (IO.userError s!"missing projection limit in {root}")
    if root == `KacLandau.Article.theorem_1_1_hierarchy then
      for name in [`KacLandau.Hierarchy.Exchange.Identify.endpoint,
          `KacLandau.Hierarchy.Exchange.Identify.fourteen] do
        unless seen.contains name do throw (IO.userError s!"missing finite step {name} in {root}")
    IO.println s!"HIERARCHY {root} local={seen.size} direct-gradient=yes concentration=no"
    return
  if root == `KacLandau.Hierarchy.Exchange.Physical.Distributional.unique ||
      root == `KacLandau.Hierarchy.Exchange.Physical.Distributional.differential then
    for name in [`KacLandau.Hierarchy.Bridge.Moll.Local.renormalized_inequality,
        `KacLandau.Hierarchy.Bridge.Moll.Equation.localize,
        `KacLandau.Hierarchy.Exchange.physical_extension,
        `KacLandau.Hierarchy.Exchange.density_probe,
        `KacLandau.Hierarchy.Exchange.Physical.localize_weight,
        `KacLandau.Hierarchy.Exchange.Physical.represent,
        `KacLandau.Hierarchy.Exchange.Physical.charge_tendsto_spatial,
        `KacLandau.Hierarchy.Exchange.Physical.forcing_lp,
        `KacLandau.Hierarchy.Exchange.tensor_transport_int,
        `KacLandau.Hierarchy.Exchange.boundary_small,
        `KacLandau.Hierarchy.Exchange.source_lower,
        `KacLandau.Hierarchy.Exchange.charge_schur,
        `KacLandau.Hierarchy.Bridge.measurable_energy_uniqueness] do
      unless seen.contains name do throw (IO.userError s!"missing distributional step {name} in {root}")
    if root == `KacLandau.Hierarchy.Exchange.Physical.Distributional.differential then
      unless seen.contains `KacLandau.Hierarchy.Bridge.Exhaustive.differential_limit do
        throw (IO.userError "missing projection limit in distributional sign theorem")
    IO.println s!"HIERARCHY {root} local={seen.size} localized=yes concentration=no"
    return
  for name in [`KacLandau.Hierarchy.Bridge.spatial_identity, `KacLandau.Hierarchy.finite_hierarchy,
      `KacLandau.Hierarchy.Bridge.ramp_convergence] do
    unless seen.contains name do throw (IO.userError s!"missing hierarchy step {name} in {root}")
  if root == `KacLandau.Hierarchy.Bridge.energy_sequence then
    for name in [`KacLandau.Hierarchy.Bridge.projection_limit,
        `KacLandau.Hierarchy.Bridge.Exhaustive.integrated_error,
        `KacLandau.SmoothSolution.strictly_positive,
        `KacLandau.Hierarchy.Difference.dual_tail] do
      unless seen.contains name do throw (IO.userError s!"missing energy step {name} in {root}")
  if root == `KacLandau.Hierarchy.Bridge.projected_energy_limit then
    for name in [`KacLandau.Hierarchy.Bridge.projection_limit,
        `KacLandau.Hierarchy.Bridge.Exhaustive.kernel_projection,
        `KacLandau.Hierarchy.Bridge.same_diff, `KacLandau.Hierarchy.Bridge.higher_diff,
        `KacLandau.Hierarchy.Bridge.Exhaustive.differential_limit] do
      unless seen.contains name do throw (IO.userError s!"missing projection step {name} in {root}")
  IO.println s!"HIERARCHY {root} local={seen.size} finite=yes concentration=no"

def run (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules ← readList (dir / "modules.txt")
  let external ← readList (dir / "external.txt")
  let roots ← readList (dir / "roots.txt")
  if modules.isEmpty || roots.isEmpty then throw (IO.userError "empty replay plan")
  for name in external do
    unless (`Mathlib).isPrefixOf name do throw (IO.userError s!"untrusted external import {name}")
  let imports : Array Import := external.map fun name => {module := name}
  let imported ← importModules imports {} 0
  let mut env := imported.toKernelEnv
  let mut names : Std.HashSet Name := {}
  let mut processed : Std.HashSet Name := {}
  let mut theorems : Std.HashSet Name := {}
  let mut repeated := 0
  let mut extra : Array Name := #[]
  let mut count := 0
  let out ← IO.getStdout
  for mod in modules do
    let path := dir / ((mod.toString.replace "." "/") ++ ".olean")
    if (← (OLeanLevel.private.adjustFileName path).pathExists) then
      throw (IO.userError s!"multi-part local object unsupported {mod}")
    let (obj, _) ← readModuleData path
    for imp in obj.imports do
      unless imp.module == `Init || external.contains imp.module || processed.contains imp.module do
        throw (IO.userError s!"unexpected or out-of-order import {imp.module} in {mod}")
    let mut incoming : Std.HashMap Name ConstantInfo := {}
    let mut duplicates : Array TheoremVal := #[]
    for ci in obj.constants do
      if incoming.contains ci.name then throw (IO.userError s!"repeated within module {ci.name}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"local axiom {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"non-kernel local declaration {mod} {ci.name}")
      if (env.find? ci.name).isSome then
        let .thmInfo t := ci | throw (IO.userError s!"repeated non-theorem {ci.name}")
        duplicates := duplicates.push t
        for dep in ci.getUsedConstantsAsSet do
          if dep == ci.name then throw (IO.userError s!"self reference {ci.name}")
          extra := extra.push dep
      if let .thmInfo _ := ci then theorems := theorems.insert ci.name
      names := names.insert ci.name
      incoming := incoming.insert ci.name ci
    env ← env.replay incoming
    for t in duplicates do
      checkRepeat env t repeated
      repeated := repeated + 1
      IO.println s!"RECHECK {mod} {t.name}"
    count := count + incoming.size
    processed := processed.insert mod
    IO.println s!"REPLAY {mod} {incoming.size}"
    out.flush
  for root in roots do
    unless theorems.contains root do throw (IO.userError s!"missing local theorem {root}")
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Physical.Distributional.unique
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Physical.Distributional.differential
  checkHierarchy env names `KacLandau.Hierarchy.Bridge.regular_limit
  checkHierarchy env names `KacLandau.Hierarchy.Bridge.projected_sequence
  checkHierarchy env names `KacLandau.Hierarchy.Bridge.projection_limit
  checkHierarchy env names `KacLandau.Hierarchy.Bridge.energy_sequence
  checkHierarchy env names `KacLandau.Hierarchy.Bridge.projected_energy_limit
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Physical.Direct.projected
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Physical.Direct.unique
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Identify.extracted
  checkHierarchy env names `KacLandau.Hierarchy.Exchange.Identify.representative
  checkHierarchy env names `KacLandau.Article.proposition_2_3_hierarchy
  checkHierarchy env names `KacLandau.Article.theorem_1_1_hierarchy
  checkAppendix env names `KacLandau.Appendix.classical_entropy_limit
  checkAppendix env names `KacLandau.Appendix.product_classical
  IO.println s!"TOTAL modules={processed.size} declarations={names.size} theorems={theorems.size} excluded=0 entries={count} repeated={repeated}"
  axiomCheck env roots names
  axiomCheck env names.toArray names extra
  IO.println "KERNEL REPLAY PASSED"

end KacAudit

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a build directory")
  KacAudit.run dir
