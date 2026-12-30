# Kac’s Program for the Landau Equation in Lean 4

Xuanrui Feng and Zhenfu Wang, [*Kac’s Program for the Landau Equation*](https://doi.org/10.1007/s00205-026-02230-3), **Archive for Rational Mechanics and Analysis 250**, Article 72 (2026).

This repository formalizes the main results of §1.3 (pp. 8–10) in Lean 4 with Mathlib. The numbering agrees with [arXiv:2506.14309v2](https://arxiv.org/html/2506.14309v2#S1.SS3). The proofs cover all interaction exponents $-3\leq\gamma\leq1$ in three dimensions, including the Coulomb case $\gamma=-3$.

For the particle SDE, correlation hierarchy and viscosity argument, see [the guide to the original proof](OriginalProof.md). It records the distributional formulation, the terminal condition and the choice of regularization for each estimate.

**Start with [Article.lean](KacLandau/Article.lean).** The theorem `KacLandau.paper` spells out the hypotheses and returns [`UniformChaos`](KacLandau/UniformResults.lean). All four limits hold uniformly in time on every finite interval $[0,T]$. For a prescribed weak solution, [Article.uniform_of_weak and Article.uniform_of_cb](KacLandau/ParticleRealization.lean) prove the same conclusions without a uniqueness hypothesis on the particle equations. The table gives the statements at a fixed time $t\in[0,T]$ and omits the namespace `KacLandau`.

| Paper | Lean theorem | Conclusion as $N\to\infty$ |
| --- | --- | --- |
| Theorem 1.1 | `Article.theorem_1_1` | Weak propagation of chaos tested against $\varphi^{\otimes k}$ for each fixed $k\geq 1$ |
| Corollary 1.3 | `Article.corollary_1_3` | $W_2(F_{N,k}(t),f_t^{\otimes k})\to0$ |
| Theorem 1.4 | `(Article.theorem_1_4 …).1` | $H(F_N(t))/N\to H(f_t)$ |
| Theorem 1.4 | `(Article.theorem_1_4 …).2` | $\int \lvert F_{N,k}(t)-f_t^{\otimes k}\rvert\to0$ |

`Article.main_results` gives the four conclusions together. For the uniform versions, use `Article.uniform` or `Article.bounded_tests`. Given `u : UniformChaos T F f`, use `u.at_time ht` to specialize to any time in the interval, including either endpoint. The theorem `u.test` allows uniformly bounded tests that vary with $N$ and $t$. The field `u.information` also gives

$$
\sup_{0\le t\le T}\int
\left|\frac{\log F_N(t,x)}{N}-H(f_t)\right|\,dF_N(t,x)\longrightarrow0 .
$$

This estimate concerns the mean absolute deviation of the log density per particle. Fisher information chaos is a separate question.

## Duality and correlations

[**Article.duality**](KacLandau/Duality.lean) constructs a symmetric bounded backward observable with the signed terminal $U$-statistic of [§2.1](https://arxiv.org/html/2506.14309v2#S2.SS1). For the same family it proves the weak backward equation, the identity between the initial pairing and the actual terminal marginal, and the two vanishing correlation pairings. The [proof map](ProofMap.md#duality-in-section-2) gives the normalization, sign and order of the limits.

| Paper | Lean theorem | What the proof establishes |
| --- | --- | --- |
| Theorem 1.1 by the hierarchy | [`Article.theorem_1_1_hierarchy`](KacLandau/HierarchyDirectArticle.lean) | Integrating the finite order-zero equation and passing to the limit via Lemma 4.5 |
| Theorem 1.1 by duality | [`Article.theorem_1_1_duality`](KacLandau/DualChaos.lean) | A direct proof at any positive final time using the squared deviation of the terminal statistic |
| §2.1 | [`Duality.identity`](KacLandau/DualIdentity.lean) | The difference of product and marginal expectations as the time integral of the derivative of a backward pairing |
| §2.1 | [`Reference.directed_cancellation`](KacLandau/DirectedCentering.lean) | Cancellation in each velocity variable of the paper’s nonsymmetric kernel $V_f$ |
| Proposition 2.2 | [`Article.proposition_2_2`](KacLandau/Directed.lean) | Weighted space-time square integrability for $V_f(v,w)$ and $V_f(v,v)$, and time integrability of the spatial $L^2$ norm |
| Proposition 2.3 | [`Article.proposition_2_3_hierarchy`](KacLandau/HierarchyIdentifyWeakStarArticle.lean) | Weak-star convergence of both rescaled correlations for the dual, with no particle ensemble as input |
| Proposition 2.3 | [`Article.proposition_2_3`](KacLandau/Correlations.lean) | The spatial squared norms of $C_{N,1}$ and $N C_{N,2}$ tend to zero uniformly on $[0,T]$ for the constructed dual |
| Proposition 2.3 | [`Article.proposition_2_3_weak_star`](KacLandau/CorrelationTests.lean) | Convergence of the time-integrated pairings against the tests specified by [`WeakStarZero`](KacLandau/WeakStar.lean) |
| Lemma 2.4 | [`Cluster.lemma_2_4`](KacLandau/Cluster.lean) | The binomial $L^2$ bound from cluster inversion, centering, orthogonality and Parseval’s identity |

The weak-star formulation uses spatial $L^2$ tests with time-integrable norm. It requires the scalar pairings to be measurable for all sufficiently large $N$. Their time integrability and convergence are proved in Lean. The uniform estimates on the spatial norms are independent of this measurability condition.

## Using the library

Import [KacLandau.lean](KacLandau.lean) in the pinned project. The following example extracts uniform $L^1$ convergence.

```lean
import KacLandau

open KacLandau Filter MeasureTheory Set

example {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (hi : FiniteFisher γ (f 0)) (hm : HighMoment γ (f 0)) (hp : 0 < T)
    (k : ℕ) (hk : 1 ≤ k) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|)
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.bounded_tests h hi hm hp sys).strong k hk
```

[Statements.lean](audit/Statements.lean) checks the types of the pointwise and uniform limits and prints the axioms used by the public theorems. [Standalone.lean](Standalone.lean) contains all proofs and interface checks in a single file with only Mathlib imports. For development, edit the modules in `KacLandau/` and regenerate the standalone file. Please use English for source comments, documentation and commit messages.

## Hypotheses and correspondence with the paper

- [`PDF`](KacLandau/Density.lean) is a nonnegative, measurable, integrable real density of mass one. Its probability measure is `P.prob`. The initial density is `f 0`, and the initial particle density is `(f 0).tensor n`.
- [`SmoothSolution`](KacLandau/WeakTrace.lean) takes a positive-time solution of the Landau equation in the [divergence form (1.2)](KacLandau/Landau.lean). The curve is continuously differentiable in Mathlib’s [Schwartz space](KacLandau/Schwartz.lean) on the positive half-line. At zero, only weak convergence against $C_c^\infty$ functions is required. Both the initial density and the solution are essentially bounded. `paper` allows different bounds.
- Following [§1.1, equation (1.3)](https://arxiv.org/html/2506.14309v2#S1.SS1), we take $\int |v|^2 f_t(v)\,dv=3$ for every nonnegative time. The proof uses mass and energy. It does not need zero momentum or uniqueness of the nonlinear solution. The bound `M ≥ 1` is convenient for estimates, and `paper` chooses it by taking a maximum.
- [`CbFamily`](KacLandau/BoundedTests.lean) supplies a unique bounded weak solution for each positive particle number. As in the weak formulation preceding (1.4), the spatial tests are $C_b^2$ functions with bounded derivatives through order two. Their expectations are continuous on the closed interval and satisfy the differential identity in the interior. Uniqueness up to almost-everywhere equality in time and space suffices. Both `paper` and `Article.bounded_tests` use this formulation.
- The numbered theorems take [`IntegratedFamily`](KacLandau/IntegratedSystem.lean), with the integral identity and $C_c^2$ tests as in the appendix. [`integrated_family_iff`](KacLandau/IntegratedSystem.lean) relates the integral and differential formulations for compactly supported tests. [`UniqueCb.compact`](KacLandau/BoundedTests.lean) uses energy cutoffs and gluing to transfer uniqueness from the test class in the main text.
- [`HighMoment`](KacLandau/Moment.lean) requires $\int\langle v\rangle^m f_0(v)\,dv<\infty$ for some real $m>\max(6,2\gamma+8)$. Here `br m v` denotes $(1+|v|^2)^{m/2}$.
- [`FiniteFisher`](KacLandau/Initial.lean) uses a weak logarithmic gradient $p$. The identity $\partial_i f_0=f_0p_i$ holds against compactly supported $C^1$ tests, and $\int\langle v\rangle^{\max(-\gamma,2\gamma+6)}|p|^2 f_0\,dv<\infty$. This formulation allows zeros of the density. [`Article.sqrt_version`](KacLandau/RootFisher.lean) takes a weighted square-integrable weak gradient of $\sqrt{f_0}$. For $C^1$ data, [`Article.classical_fisher`](KacLandau/ClassicalFisher.lean) accepts the integral involving $\nabla\log f_0$ directly. Only this last interface requires the additional regularity.
- [`Article.coulomb`](KacLandau/RootFisher.lean) spells out the endpoint assumptions, with Fisher weight $\langle v\rangle^3$ and moment order $m>6$.

## Marginals, transport and entropy

The velocity space is `EuclideanSpace ℝ (Fin 3)`, and configurations have type `Fin n → Velocity`. For $k\le N$, [`PDF.marginal`](KacLandau/Marginal.lean) integrates out the last $N-k$ velocities. The theorem `PDF.mp_marginal` identifies the resulting probability law with the pushforward onto the first $k$ coordinates. For $N<k$, the definition uses $f_t^{\otimes k}$ to extend the sequence to all natural numbers. This affects only a finite prefix. The master equation hypotheses concern only positive particle numbers.

The [transport cost](KacLandau/Space.lean) is $\sum_{i=1}^k |x_i-y_i|^2$, the squared Euclidean distance on the concatenated velocities. The function `wasserstein₂` takes the square root of the infimum of the expected cost over couplings. [Admissible.lean](KacLandau/Admissible.lean) proves that couplings exist, that every such cost is integrable with expectation at most $12k$, and that the usual infimum formula holds. It also proves integrability of the entropy integrand in $H(P)=\int P\log P$.

## Scope of the proofs

As in [§1.3](https://arxiv.org/html/2506.14309v2#S1.SS3), the main results take the solutions as inputs. Global well-posedness of the general nonlinear Landau equation is outside the formalization. Remark 1.2 reviews the relevant literature. For the particle equations, [Appendix.well_posed](KacLandau/AppendixNextUnique.lean) proves existence and uniqueness of bounded integrated weak solutions throughout $-3\leq\gamma\leq1$, including correlated bounded initial densities. The library retains the earlier interfaces that bundle a solution with uniqueness.

- [Article.sde_family](KacLandau/ParticleRealization.lean) constructs the particle systems for all sizes, identifies every time marginal with the prescribed weak solution, proves entropy monotonicity and obtains all four uniform limits.
- [IntegratedWeak.projected_dissipation](KacLandau/AppendixNextDissipation.lean) proves the entropy inequality on every subinterval for finite-energy data.
- [`Article.exists_family`](KacLandau/Article.lean) constructs a family of particle laws satisfying the integrated weak equation for compactly supported tests and all uniform limits. It requires neither given particle solutions nor particle uniqueness.
- [`MaxwellMolecules.well_posed`](KacLandau/Example.lean) proves existence and uniqueness for the particle equation with product initial data when $\gamma=0$. In this case `MaxwellMolecules.uniform` applies to a given weak solution without a uniqueness hypothesis.
- [`Equilibrium.solution`](KacLandau/Maxwell.lean) and [`Equilibrium.particle`](KacLandau/Stationary.lean) give the Maxwellian equilibrium and its product equilibrium throughout the parameter range. For $\gamma=0$, [`Equilibrium.example_all`](KacLandau/Example.lean) applies `paper` directly with $T>0$ as its only input.

The [proof map](ProofMap.md) explains the argument. The probabilistic part draws on Toan T. Nguyen’s [*Tensorization Defect in Meanfield Regimes*, §2](https://arxiv.org/html/2612.18937v1#S2). It uses the defect of the product law and contiguity to obtain the limits. All estimates and probabilistic arguments needed for these results are proved here.

### Following the original proof

The [section-by-section guide](OriginalProof.md) links the proofs to the corresponding displays in arXiv v2 and records the changes to the initial regularization, barrier and entropy coefficients.

| Topic | Verified results | Scope |
| --- | --- | --- |
| §§2 and 4 | [Identification of extracted limits](KacLandau/HierarchyIdentifyLimit.lean), [direct gradient estimate](KacLandau/HierarchyDirectSign.lean), [the fourteen limits and strong terminal trace](KacLandau/HierarchyIdentifySequence.lean), [Proposition 2.3](KacLandau/HierarchyIdentifyWeakStarArticle.lean) and [Theorem 1.1](KacLandau/HierarchyDirectArticle.lean) | Symmetry is proved for the extracted limits. The argument uses the finite equations and the signed energy limit. |
| §1.2 | [Article.sde_exists](KacLandau/SDEMeshArticle.lean) constructs continuous particles and adapted antisymmetric Brownian drivers, proves joint-past independence and identifies the ordered stochastic integrals | Bounded product data |
| Appendix A | [Classical viscous solutions](KacLandau/ParabolicSpaceSolvability.lean), [entropy and dissipation](KacLandau/ParabolicSpaceLimit.lean), [product approximation](KacLandau/AppendixProductClassical.lean) and [joint Fisher monotonicity](KacLandau/JointFullWeak.lean) | All particle numbers and $-3\le\gamma\le1$. The Fisher result is for the weak master law with exchangeable initial data. |

[Kernel replay](audit/Replay.lean) checks the hierarchy proof in stages. The identification of the extracted equation precedes uniqueness. The sign of the integrated differential term follows from the exchange cancellation and the diffusion estimate. Theorem 1.1 then uses uniqueness, the finite endpoint identity and all fourteen limits. These dependency checks exclude the concentration and variance arguments.

**At fixed positive viscosity the hard cutoff can increase joint Fisher information.** [Appendix.hard_cutoff_counterexample](KacLandau/HardCounterexample.lean) gives a positive classical solution with $N=2$, $\gamma=-3$ and smooth product data between Gaussian bounds. The one-particle density has mass one, zero momentum and kinetic energy three. For each $D>0$ and all sufficiently small $\varepsilon>0$, suitable data give $D I(F(0))<I(F(t))<\infty$ at some $0<t<\varepsilon$. The data may depend on $D$ and $\varepsilon$. See the [proof and exact scope](OriginalProof.md#fixed-positive-viscosity).

**The formula printed in Appendix A also admits a fixed-input counterexample.** [Printed.fixed_input_counterexample](KacLandau/PrintedCounterexample.lean) keeps one smooth compactly supported $f_0$, one mollifier and one cutoff throughout the family. At $N=2$, $\gamma=-3$, one member has strictly increasing information between time zero and a time $0<t<\varepsilon_*$, with both values finite. Normalizing by the conserved mass preserves this inequality. The violating $\varepsilon_*$ can be chosen below any prescribed threshold, with $f_0$ and the cutoff allowed to depend on the threshold.

For the formula as printed, [Printed.no_uniform_bound](KacLandau/PrintedCounterexample.lean) proves $I(F_\varepsilon(t))\to+\infty$ uniformly on each bounded time interval for **every** fixed input probability density and every $-3\le\gamma\le1$ at $N=2$. This uses the unnormalized mass. See the [quantifiers and proof](OriginalProof.md#one-fixed-input-for-the-printed-family).

For the limiting weak master law, the [monotonicity proof](OriginalProof.md#joint-fisher-information) uses a positive smooth angular frequency and uniqueness. The proof of classical solvability and the entropy argument use the original cutoff.

[Article.all_positive_levels](KacLandau/HierarchyAllLevels.lean) separately proves strong decay of the binomially weighted correlations of the collision-walk dual, uniformly in time, even when the positive level varies with the particle number.

## Building and checking the proofs

The [toolchain](lean-toolchain) pins Lean 4.34.0-rc2 at `6a10ac8c22beadecabdbb0919c2b50214762f91d`. The [Lake manifest](lake-manifest.json) pins Mathlib at `369aeb92f434826041d430d3b015d6ab0006bf72`. The other eight dependencies are listed in [dependency-lock.json](dependency-lock.json).

To check the recorded evidence from the repository root, run

```sh
python3 verify.py --check-report --standalone
```

This requires Python 3.9 or later. It checks the sources, import graph, report and logs, and reconstructs the standalone file byte for byte. It does not run Lean.

For a fresh Lean check, install elan, Git and Python, then run

```sh
lake --no-cache exe cache get $(cat audit/external.txt)
lake --no-cache build KacLandau
python3 verify.py --standalone
```

To check just the standalone file once the dependencies are ready, run

```sh
lake env lean -j2 --tstack=16384 -DautoImplicit=false -DwarningAsError=true Standalone.lean
```

[verify.py](verify.py) uses a separate build directory by default. It checks the toolchain and dependency revisions, compiles all local modules in dependency order, checks the public theorems in a fresh process, then runs [Replay.lean](audit/Replay.lean) to resubmit the local declarations to the Lean kernel. The `--standalone` flag also checks that the combined file matches the modules and compiles it without importing local build products. After editing a module or the interface checks, run `python3 verify.py --export-only` to regenerate the file.

The default is two concurrent compilation jobs. To resume an interrupted check, append `--resume` and the build directory printed on the first line of the log. The verifier checks dependency, source and artifact hashes before reusing any compiled module.

### Verification record

The project was checked using both `lake --no-cache build KacLandau` and the independent module build in `verify.py`. The kernel replays of the two builds agreed byte for byte. The [modular interface output](audit/statements.log) and [standalone output](audit/standalone.log) also agree byte for byte and show the hypotheses and conclusions printed by Lean.

The [kernel replay](audit/kernel.log) covers 984 local modules and 12,478 distinct declarations, including 9,569 theorems. It separately checks 56 repeated proofs of identically named theorems. The dependency closures of the [606 audited theorems](audit/roots.txt) and of all local declarations use only `propext`, `Classical.choice` and `Quot.sound`. The checked declarations use no custom axioms or proof placeholders.

The [full report](audit/verification.json) records the toolchain, dependencies, compiler flags, source hashes and log hashes. The [input record](audit/inputs.json) includes the hashes of the arXiv source files. The recorded verification platform is macOS ARM64. No Linux container check is claimed.
