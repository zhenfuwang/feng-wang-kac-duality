# The hierarchy, particle dynamics and Appendix A

This guide follows [Feng and Wang, arXiv:2506.14309v2](https://arxiv.org/html/2506.14309v2). The [input record](audit/inputs.json) identifies the TeX source. It has one appendix, **Well-posedness of the Master Equation**. The names below omit the prefix `KacLandau`. In the hierarchy section `Bridge` abbreviates `KacLandau.Hierarchy.Bridge`. See the [printed theorem types](audit/statements.log) for exact quantifiers.

**Scope.** Start with [Bridge.regular_limit](KacLandau/HierarchyRegularLimit.lean) for the finite hierarchy, weakly continuous slices and terminal data, [SDE.Driver.exists_ordered_process](KacLandau/SDEDriverSystemOrdered.lean) for the antisymmetric channel construction, and [Appendix.projected_root_solution](KacLandau/EntropyRootCartesian.lean) for the entropy inequality. The sections below give the remaining hypotheses and open steps. The main results of §1.3 have a [separate proof](ProofMap.md).

## Sections 2 and 4. Correlations

| Paper | Lean result | What the proof establishes |
| --- | --- | --- |
| Lemma 2.5 | [Hierarchy.Compactness.lemma_2_5](KacLandau/HierarchyCompactLimit.lean) | One strictly increasing subsequence works at all levels for both normalizations and all admissible mixed tests. It takes bounded symmetric observables with jointly measurable weighted representatives. |
| Lemma 4.1 | [Hierarchy.finite_hierarchy](KacLandau/HierarchyPairs.lean) | Differentiates actual marginal and cumulant pairings of a backward representative. The spatial tests are products of $C^2$ probability densities with rapid decay through order two. |
| Lemma 4.2 | [Hierarchy.contrast_rhs](KacLandau/HierarchyFinite.lean) and [Hierarchy.external_kernel](KacLandau/HierarchyKernel.lean) | Inclusion–exclusion gives four groups, with the one- and two-label deletions counted explicitly. The hidden pair block equals the averaged ordered kernel pairing. |
| Lemma 4.2 | [Rows.split and Rows.fourteen](KacLandau/HierarchyInsert.lean) | Two distinguished hidden labels and a centered table of marginal contractions give the fourteen terms, including both orders of a double deletion. |
| Corollary 4.3 | [Rows.adjoint_terms](KacLandau/HierarchyAdjointLimit.lean) and [Rows.endpoint_ramps](KacLandau/HierarchyIntegralTrace.lean) | Passes each integral to the limit against the weighted adjoint and proves time integrability and convergence of the terminal ramp tests. The assumptions on mixed-test convergence, boundedness and symmetric slices are explicit. |
| Lemma 4.4 | [Hierarchy.lemma_4_4 and terminal_l2](KacLandau/HierarchyTerminalLimit.lean) | Computes the rescaled terminal statistic, including level zero, and proves uniform and spatial $L^2$ convergence. |
| Lemma 4.5 | [Hierarchy.uniqueness_of_variational](KacLandau/HierarchyEnergyWeak.lean) and [positive_levels](KacLandau/HierarchyEnergyFinal.lean) | Derives the energy identity for regular variational solutions. An integrated balance suffices for uniqueness with zero terminal data. A nonzero level-zero mean is compatible with vanishing at every positive level. |
| Proposition 2.3 | [Hierarchy.Compactness.full_sequence](KacLandau/HierarchyConvergence.lean) | Given identification of every subsequential limit and its weak terminal trace, each fixed positive level converges to zero against every admissible mixed space-time test along the full sequence. |

In Lemma 4.1 the mixed term sums over **retained** labels $1,\ldots,n$. This follows the pair decomposition in the proof. The displayed statement in v2 has $N$ as the upper index. The implementation averages over hidden labels before using any symmetry. The [product test argument](KacLandau/HierarchyWeak.lean) differentiates the moving reference law in $L^1$ and puts the generator on the test.

The [energy estimate](KacLandau/HierarchyEnergyTerms.lean) controls the exchange and higher-level terms by Cauchy–Schwarz. The diffusion contribution is nonnegative. [HierarchyEnergy.lean](KacLandau/HierarchyEnergy.lean) uses the characteristic weights on the squared norms and descends from high levels. This avoids division by vanishing norms and differentiation of the infinite series.

### Which integrals converge

The table below uses the [Lean names of the summands](KacLandau/HierarchyInsert.lean). A term involving a correlation of order $r$ carries the factor $\sqrt{\binom Nr}$. The [coefficient computation](KacLandau/HierarchyScalingLimit.lean) then expresses the equation at order $n$. Empty sums contribute zero.

| Group | Terms in display order | Correlation orders |
| --- | --- | --- |
| $T_1$ | `innerSame`, `innerDrop` | $n$, $n-1$ |
| $T_2$ | `external`, `outerReplace`, `outerExchange`, `externalDrop`, `outerSelf`, `diagonalDrop` | $n+1$, $n$, $n$, $n-1$, $n$, $n-1$ |
| $T_3$ | `pairUpTwo`, `pairUp`, `kernelSame` | $n+2$, $n+1$, $n$ |
| $T_4$ | `scoreUp`, `singleSame`, `scoreDrop` | $n+1$, $n$, $n-1$ |

[Hierarchy.integrals](KacLandau/HierarchyIntegrals.lean) puts the Cartesian pair operator on the product of the test and the moving density. [The adjoint identity](KacLandau/HierarchyAdjointIdentity.lean) justifies the weighted formula even when the density vanishes. [SmoothTest](KacLandau/HierarchyTestDerivative.lean) requires joint measurability of the test and its relative derivatives and uniform bounds through order two in space. It includes a bounded measurable time multiplier times any $C_b^2$ spatial test by [SmoothTest.separable](KacLandau/HierarchyTimeTest.lean).

At the Coulomb endpoint the local drift can behave like $|v-w|^{-2}$. [Conditional averaging](KacLandau/HierarchyEnvelope.lean) controls the integral when either velocity is absent. When both are present, [swapping the retained variables](KacLandau/HierarchySwap.lean) produces a difference of first derivatives. The Hessian bound gives a factor of $|v-w|$, so the square is locally integrable. [The mixed derivative estimate](KacLandau/HierarchyGradient.lean) handles the diffusion matrix times the logarithmic gradient using weighted Fisher dissipation.

### The finite spatial identities

[Bridge.spatial_identity](KacLandau/HierarchySpatial.lean) proves the finite split for every positive time, every admissible localized product and every symmetric bounded dual test. It uses $R$ slots with two distinct unused labels and $N\ge R$. The construction for a level $n$ uses $R=n+2$.

1. [Sampling](KacLandau/HierarchySpatialSample.lean) expresses a marginal pairing by replacing the retained coordinates on the product space. The [angular difference quotient](KacLandau/HierarchySpatialAngle.lean) transfers a selected edge to this pairing. An edge missing both sampled labels gives zero.
2. [Centering](KacLandau/HierarchySpatialMass.lean) and relabeling under an injection give the [internal and mixed](KacLandau/HierarchySpatialMixed.lean), [external](KacLandau/HierarchySpatialExternal.lean) and [time](KacLandau/HierarchySpatialHidden.lean) identities. They include the deleted labels in the inclusion–exclusion sums.
3. [The signed conversion](KacLandau/HierarchySpatialSigned.lean) and [Placement.split](KacLandau/HierarchySpatialTable.lean) identify these four blocks with the fourteen tested contractions. [Bridge.patch](KacLandau/HierarchyPatch.lean) supplies the quotient test where the product density is bounded below on the support of the test.

### The limit and the terminal value

[Bridge.regular_limit](KacLandau/HierarchyRegularLimit.lean) starts from the smooth Landau solution, the Fisher and moment hypotheses at time zero, a positive time horizon and a bounded continuous observable. It constructs the dual from the backward equation. Every increasing sequence of particle numbers has a further subsequence common to all levels. The theorem uses neither the concentration estimate nor uniqueness of the particle equation. The [kernel replay](audit/Replay.lean) checks that the proof depends on the finite spatial identity, differentiation of the finite hierarchy and ramp convergence, and excludes the concentration and variance results.

For a product of smooth profile densities $g$ supported where $f_t^{\otimes n}$ has a positive lower bound on $[\delta,r]\subset(0,T]$, write $Y$ for its pairing with the limit and $Z$ for the four surviving projected terms. The [intermediate ramp identity](KacLandau/HierarchyInteriorRamp.lean) gives

$$
(r-s)Y(r)=\int_s^r Y(t)\,dt+\int_s^r(t-s)Z(t)\,dt,\qquad \delta<s<r.
$$

Both integrals are limits of the corresponding finite tests. [Regularity on overlapping intervals](KacLandau/HierarchyInterior.lean) gives an absolutely continuous representative with derivative $Z$ almost everywhere. The finite pairings converge at each time in $(\delta,r]$. [WeakTrace.distribution](KacLandau/HierarchyPatchWeak.lean) also allows time tests reaching the final endpoint.

At every positive level, write $F_t$ for the representative of $\sqrt{f_t^{\otimes n}}\,\bar C_n(t)$. Local products [separate the cluster points](KacLandau/HierarchySliceRoots.lean) at each positive time. [Interior.at_time](KacLandau/HierarchySliceLimit.lean) gives weak convergence of the lifted slices against all spatial $L^2(dv)$ tests along the same subsequence. [Scalar identification](KacLandau/HierarchySliceScalar.lean) and [separability](KacLandau/HierarchySliceIdentify.lean) show that the representatives agree almost everywhere with the space-time limit. The chosen slices satisfy $\|F_t\|_2\le B^k$ at every positive time, where $B>0$ bounds the observable. They vanish almost everywhere on the zero set of $f_t^{\otimes n}$. Dividing by the square root on the positive set therefore recovers a representative in the weighted space.

For each $\tau\in(0,T]$ and $g\in L^2(f_\tau^{\otimes n})$, the function

$$
t\longmapsto \int F_t(v)\sqrt{f_\tau^{\otimes n}(v)}\,g(v)\,dv
$$

is [continuous at $\tau$ relative to $(0,T]$](KacLandau/HierarchySliceTrace.lean). This gives an ordinary weak left trace at $T$, where $F_T=0$ almost everywhere. For the original measurable version, [the essential limit](KacLandau/HierarchyPatchLimit.lean) and [terminal averages](KacLandau/HierarchyPatchAverage.lean) are independent of changes on a null set of times. At level zero the affine correction in the signed observable survives. Its [absolutely continuous scalar representative](KacLandau/HierarchyZeroTrace.lean) ends at $(\int\varphi f_T)^k$.

### The energy step in Lemma 4.5

For a finite set of localized products, [Frame.projection](KacLandau/HierarchyPatchProjection.lean) uses the moving Gram matrix. [Frame.tail](KacLandau/HierarchyPatchFrame.lean) proves the exact projected energy identity. [The projected estimate](KacLandau/HierarchyPatchEstimate.lean) bounds the energy by a backward integral involving levels $n$ and $n+2$, the squared projection error and the integral of the negative part of a spatial discrepancy. [Measurable energy uniqueness](KacLandau/HierarchyPatchVolterra.lean) applies once the two errors vanish.

**Remaining work on the original route.** [Bridge.projected_sequence](KacLandau/HierarchyPatchSequence.lean) proves full-sequence convergence at each positive level given [System.Approximates](KacLandau/HierarchyPatchApproximation.lean). Constructing these systems for the extracted limits remains open. One needs nonsingular Gram matrices on intervals exhausting positive time, almost-everywhere convergence in weighted spatial $L^2$ and integrable negative discrepancies tending to zero in $L^1$ in time. The discrepancy compares the adjoint equation paired with the projected coefficients to the spatial energy form of the projection. The weak continuity theorem alone does not justify differentiating the full squared norm.

[Hierarchy.hierarchy_integrals](KacLandau/HierarchyIntegrals.lean) gives a smooth representative and a strong terminal trace by a separate argument using [collision concentration](KacLandau/BackwardVariance.lean) under the hypotheses of the main duality theorem.

**Independent check.** [Article.all_positive_levels](KacLandau/HierarchyAllLevels.lean) applies the collision-walk variance estimate to the signed dual. For any sequence $r_N>0$, even one growing with $N$, the squared spatial $L^2$ norm of $\sqrt{\binom N{r_N}}\,C_{N,r_N}$ tends uniformly to zero on $[0,T]$. The convention is zero when $r_N>N$. This proof uses the hypotheses of the existing duality theorem and bypasses the identification problem.

## Section 1.2. The particle system

1. [WienerExtension.lean](KacLandau/WienerExtension.lean) extends the consistent finite-dimensional Gaussian laws to a probability measure on paths. [Wiener.lean](KacLandau/Wiener.lean) constructs a continuous modification using fourth moments and nested grids. [SDE.iid_source](KacLandau/SDEInitial.lean) places the product initial data and all independent Brownian paths on a common probability space. Reversing an edge negates its increment.
2. [SDECoefficients.lean](KacLandau/SDECoefficients.lean) verifies the positive semidefinite square root and its covariance. [SDE.generator_eq_master](KacLandau/SDEGenerator.lean) identifies the generator with the Cartesian master operator, with drift factor $2/N$ and noise factor $\sqrt{2/N}$.
3. [Article.sde](KacLandau/SDE.lean) assumes [ItoExpansion](KacLandau/SDEIto.lean), the one-time densities, their uniform essential bound and product initial law. The expansion includes continuity, independence of each scalar channel’s future increment from the current state, integrability and the $L^1$ Itô formula via left sums for compactly supported $C^2$ tests. The conclusions are the coordinate equations in probability at fixed times, simultaneous pathwise conservation of momentum and energy, and the integrated weak master equation.

### General bounded product initial data

[SDE.Approx.exists_martingale_process](KacLandau/SDEMartingale.lean) takes a probability density $P$ with an essential upper bound $M>0$, any particle number $N$, any $T>0$ and $-3\leq\gamma\leq 1$. It constructs a process $X$ with initial law $P^{\otimes N}$, continuous paths and pathwise conservation of momentum and energy. Its one-time laws are exchangeable, have densities bounded by $M^N$ and solve the integrated master equation on $[0,T]$. For every compactly supported $C^2$ test $u$,

$$
u(X_t)-\int_0^t (L_N u)(X_s)\,ds
$$

is a Mathlib martingale for the natural filtration of $X$. The proof has four steps.

1. [Collision walks](KacLandau/SDEApproxWalk.lean) use independent increments of a Wiener path, independent of the initial state. Each update conserves both invariants.
2. [Tightness](KacLandau/SDEApproxPath.lean) in the topology of pointwise convergence gives a law on trajectories. [SDEApproxProblem.lean](KacLandau/SDEApproxProblem.lean) passes to integrated identities against past observations by approximating the singular generator in $L^1$.
3. [The fourth-moment bound](KacLandau/SDEContinuityCoulomb.lean) for compactly supported $C^2$ observables taking values in $[0,1]$ is of order $|t-s|^{6/5}$ at small time increments. The near-diagonal estimate uses the integrable power $-5/2$. [Nested grids](KacLandau/SDEContinuityGrid.lean) and [localization](KacLandau/SDEContinuityVersion.lean) give a continuous modification.
4. [SDEContinuity.lean](KacLandau/SDEContinuity.lean) places the time integral inside the expectation. [SDEMartingaleHistory.lean](KacLandau/SDEMartingaleHistory.lean) extends the identities from continuous finite histories to all events in the natural filtration.

### Ordered channels and particle integrals

[SDE.Approx.exists_isometric_process](KacLandau/SDEDriver.lean) constructs the square-integrable compensated observables. The [product martingale](KacLandau/SDEDriverProduct.lean) identifies their brackets. The [conditional isometry](KacLandau/SDEDriverIsometry.lean) defines the integral on the span of observable integrands. [Hilbert space completion](KacLandau/SDEDriverHilbert.lean) extends it to the closure of this span. An [independent Wiener integral](KacLandau/SDEDriverResidual.lean) supplies the orthogonal complement on a product space.

[SDE.Driver.exists_ordered_process](KacLandau/SDEDriverSystemOrdered.lean) gives a three-dimensional array $Z^{ij}=-Z^{ji}$ with $Z^{ii}=0$. The channels start at zero almost surely and are continuous in mean square. For $s\le t$ their increments have conditional mean zero given the past of $X$ and satisfy

$$
\mathbb E[\Delta Z^{ij}_a \Delta Z^{kl}_b\mid\mathcal F_s^X]
=(t-s)\delta_{ab}(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk}).
$$

The [particle integral](KacLandau/SDEDriverParticles.lean) uses the ordered coefficient $\sqrt{2/N}\,\sigma(v^i-v^j)$ and the drift factor $2/N$. Conservation of energy makes the localized integrals stabilize almost surely at each fixed time. Their value is the velocity increment minus the integrated drift. The finite left sums in [ordered_particle_sum](KacLandau/SDEDriverSystemOrdered.lean) have the ordered antisymmetric form.

**Remaining SDE problem.** The completed channel increments still need a proof of the independent Gaussian law given the **joint past of the particles and the channels**. The [conditional Fourier formula](KacLandau/SDEDriverRepresentation.lean) conditions on the particle trajectory. Sample continuity of the completed channels and convergence of the left sums to the constructed integral also remain open. The Brownian representation required by the paper and the input to [Article.sde](KacLandau/SDE.lean) therefore remain to be established for general bounded product data.

## Appendix A. Viscosity and entropy

### Initial density

The displayed initial regularization in v2 contains an additive $\varepsilon$ throughout the ball of radius $1/\varepsilon$. For every nonnegative mollified core the resulting mass satisfies

$$
\int f_{0,\varepsilon}(v)\,dv \;\ge\; |B_1|\,\varepsilon^{-2}.
$$

[Appendix.printed_mass_obstruction](KacLandau/AppendixInitialMass.lean) proves divergence. [Appendix.initial_regularization](KacLandau/AppendixInitial.lean) instead normalizes a smooth nonnegative compact core plus a small Maxwellian. It proves a uniform upper bound, two-sided Gaussian bounds with constants depending on the approximation, and $L^1$ convergence of each tensor power.

### From classical solutions to weak solutions

- [Barrier.proposition_A_1](KacLandau/BarrierAppendix.lean) gives nonnegativity, the upper bound and mass conservation. [Comparison](KacLandau/BarrierComparison.lean) gives classical uniqueness. The [strict barrier](KacLandau/BarrierMaximum.lean) uses $(6N\varepsilon+1)t$ since $\Delta\sum_i |v_i|^2=6N$. For unit mass and finite initial energy, [energy](KacLandau/BarrierEnergy.lean) increases by $6N\varepsilon t$.
- [Barrier.regularized_lOne](KacLandau/Viscosity.lean) proves strong $L^1$ convergence of the varying generator tests, including at $\gamma=-3$. [ViscosityCompact.lean](KacLandau/ViscosityCompact.lean) uses a common weak $L^2$ subnet and radial tests to preserve mass. [ViscosityLimit.lean](KacLandau/ViscosityLimit.lean) passes to the integrated equation, with uniform convergence in time against every fixed $L^1$ test.
- [Appendix.weak_from_classical](KacLandau/AppendixInitialLimit.lean) constructs a solution for $P^{\otimes n}$ with $P$ essentially bounded, $-3\le\gamma\le1$ and $T\ge0$, given classical solvability for the viscous problems with smooth Gaussian-bounded data. [Barrier.Approximation.converges](KacLandau/AppendixConstruction.lean) upgrades convergence to the entire sequence given uniqueness of the limiting integrated weak solution.
- [IntegratedWeak.momentum_energy_law](KacLandau/AppendixInvariants.lean) proves conservation of the joint law of momentum and energy for any integrated weak solution. Expectations follow under the moment hypotheses. This argument uses energy cutoffs and characteristic functions.

### Entropy

[Barrier.Entropy.production_eq_root](KacLandau/AppendixSquareRoot.lean) proves for positive regular densities that $F(D\log F)^{\otimes2}=4(D\sqrt F)^{\otimes2}$ after contraction with the diffusion matrix. Here $D=\nabla_i-\nabla_j$. The ordered-pair normalization $1/(2N)$ on the logarithmic form therefore corresponds to $4/(2N)$ on the square-root form.

[Appendix.prepared_data](KacLandau/EntropyDataTensor.lean) strengthens the smooth approximation for bounded densities of finite kinetic energy. A weighted approximation and a summable error give one sequence for all tensor powers. Both initial energy and initial entropy converge.

[Barrier.Entropy.gaussian_balance](KacLandau/EntropyBalanceInitial.lean) derives the regularized entropy balance from the classical equation, Gaussian bounds on the product initial density and continuity of the right-hand side. The proof uses comparison, spatial cutoffs and the entropy chain rule. [Appendix.uniform_entropy_bound](KacLandau/EntropyData.lean) bounds the absolute entropy integral and the integrated production uniformly in time and in the regularization index.

[Appendix.weak_entropy_from_classical](KacLandau/EntropyData.lean) uses the same regularized laws in the weak limit and in the balance. Take initial data $P^{\otimes n}$ with $P$ essentially bounded and of finite kinetic energy, $-3\le\gamma\le1$ and $T\ge0$. Assume [ClassicalSolvability](KacLandau/AppendixInitialLimit.lean) on $[0,T+1]$, including continuity of the regularized right-hand side. The resulting bounded weak solution $G$ conserves energy. Its variational dissipation is bounded above by the liminf of the regularized production integrals along the selected subnet. For every $t\in[0,T]$ the inequality reads

$$
H(G_t)+D_\gamma(G;0,t)\le nH(P).
$$

For a nonsmooth limiting law, [Appendix.weak_score_solution](KacLandau/EntropyWeak.lean) constructs a family of distributional angular scores in the weighted $L^2$ spaces. [Hilbert space duality](KacLandau/EntropyWeakRiesz.lean) gives a representative at almost every time. [The minimum-norm property](KacLandau/EntropyWeakTime.lean) determines the score uniquely in the weighted space. Its squared norm is integrable and its integral on every $[0,t]$ equals the variational dissipation. The pairings against fixed compactly supported $C^1$ test fields whose components avoid their respective collision diagonals have continuous representatives. These statements do not require a jointly measurable pointwise choice of the score. [Barrier.Entropy.identify_cartesian](KacLandau/EntropyBalanceIdentification.lean) gives the Cartesian formula for densities that are strictly positive and $C^2$ at almost every time. It uses an admissible cutoff, continuity of the pairings and bounded variational costs, all available for the constructed limit.

### The square root at vacuum and entropy on subintervals

[Appendix.weak_root_solution](KacLandau/EntropyRoot.lean) passes from the weak score to angular derivatives of $\sqrt G$ in the sense of distributions. The argument uses regularization, the chain rule and removal of the cutoff near the collision diagonals. The derivatives vanish on vacuum. [Appendix.projected_root_solution](KacLandau/EntropyRootCartesian.lean) constructs the transverse Cartesian field $Q_{ij}$, zero on the diagonal and orthogonal to $v^i-v^j$ almost everywhere. The angular identities hold against compact $C^1$ tests across the diagonals. The production density is

$$
\frac{4}{2N}\sum_{i,j} Q_{ij}\cdot a(v^i-v^j)Q_{ij}.
$$

This identifies the projected derivatives needed by the diffusion form. A full longitudinal Sobolev derivative and joint space-time measurability of the chosen field are outside the conclusion.

For any bounded initial configuration density with finite kinetic energy, including correlated data, [Appendix.exists_entropy_le_initial](KacLandau/EntropyRootMonotone.lean) constructs an integrated weak solution with $H(G_t)\le H(G_0)$ by collision approximations. This result is independent of classical solvability and uniqueness. With uniqueness for the original datum, restarting gives [entropy monotonicity](KacLandau/EntropyRootMonotone.lean).

[Appendix.correlated_projected_solution](KacLandau/EntropyRootDissipation.lean) gives the projected entropy inequality from time zero for correlated data under classical solvability of the viscous problems. With uniqueness for the original datum, [UniqueIntegrated.projected_dissipation](KacLandau/EntropyRootDissipation.lean) supplies one family of projected derivatives for all $0\le s\le t\le T$ and bounds the integrated production on $(s,t]$ by $H(G_s)-H(G_t)$. [Entropy rigidity](KacLandau/EntropyRootRigidity.lean) identifies stationary solutions in the stated entropy class, including Maxwellian products.

**Remaining analytic inputs.** Classical solvability for the viscous equations and uniqueness of general bounded weak solutions remain open in Lean. Appendix A cites Carrillo and Guo for control of the joint Fisher information. The proof of its monotonicity for the particle law is also open here.
