# The hierarchy, particle dynamics and Appendix A

This guide follows [Feng and Wang, arXiv:2506.14309v2](https://arxiv.org/html/2506.14309v2). The [input record](audit/inputs.json) identifies the TeX source. It has one appendix, **Well-posedness of the Master Equation**. The names below omit the prefix `KacLandau`. See the [printed theorem types](audit/statements.log) for exact quantifiers.

**Scope.** The finite hierarchy, Brownian drivers and several steps of the viscosity argument have complete Lean proofs. The passage to a regular limiting hierarchy, the general interacting SDE and the classical parabolic existence input remain open in this development. The main results of §1.3 have a [separate proof](ProofMap.md) that does not require those steps.

## Sections 2 and 4. Correlations

| Paper | Lean result | What the proof establishes |
| --- | --- | --- |
| Lemma 2.5 | [Hierarchy.Compactness.lemma_2_5](KacLandau/HierarchyCompactLimit.lean) | One strictly increasing subsequence works at all levels for both normalizations and all admissible mixed tests. It takes bounded symmetric observables with jointly measurable weighted representatives. |
| Lemma 4.1 | [Hierarchy.finite_hierarchy](KacLandau/HierarchyPairs.lean) | Differentiates actual marginal and cumulant pairings of a backward representative. The spatial tests are products of smooth, rapidly decaying probability densities. |
| Lemma 4.2 | [Hierarchy.contrast_rhs](KacLandau/HierarchyFinite.lean) and [Hierarchy.external_kernel](KacLandau/HierarchyKernel.lean) | Inclusion–exclusion gives four groups, with the one- and two-label deletions counted explicitly. The hidden pair block equals the averaged ordered kernel pairing. |
| Corollary 4.3 | [Hierarchy.Scaling.coefficient_limit](KacLandau/HierarchyScalingLimit.lean) and [Hierarchy.distributional_limit](KacLandau/HierarchyDistribution.lean) | Computes all fourteen coefficient limits and passes the tested equation to the limit assuming the indicated splitting, integrability and scalar convergence. Time differentiation falls on the test. |
| Lemma 4.4 | [Hierarchy.lemma_4_4 and terminal_l2](KacLandau/HierarchyTerminalLimit.lean) | Computes the rescaled terminal statistic, including level zero, and proves uniform and spatial $L^2$ convergence. |
| Lemma 4.5 | [Hierarchy.uniqueness_of_variational](KacLandau/HierarchyEnergyWeak.lean) and [positive_levels](KacLandau/HierarchyEnergyFinal.lean) | Derives the energy identity for regular variational solutions. An integrated balance suffices for uniqueness with zero terminal data. A nonzero level-zero mean is compatible with vanishing at every positive level. |
| Proposition 2.3 | [Hierarchy.Compactness.full_sequence](KacLandau/HierarchyConvergence.lean) | Given identification of every subsequential limit and its weak terminal trace, all positive levels converge weakly to zero along the full sequence. |

In Lemma 4.1 the mixed term sums over **retained** labels $1,\ldots,n$. This follows the pair decomposition in the proof. The displayed statement in v2 has $N$ as the upper index. The implementation averages over hidden labels before using any symmetry. The [product test argument](KacLandau/HierarchyWeak.lean) differentiates the moving reference law in $L^1$ and puts the generator on the test.

The [energy estimate](KacLandau/HierarchyEnergyTerms.lean) controls the exchange and higher-level terms by Cauchy–Schwarz. The diffusion contribution is nonnegative. [HierarchyEnergy.lean](KacLandau/HierarchyEnergy.lean) uses the characteristic weights on the squared norms and descends from high levels. This avoids division by vanishing norms and differentiation of the infinite series.

**Remaining identification problem.** The grouped equation does not identify each of the fourteen individual spatial contractions. [Scaling.Split](KacLandau/HierarchyScalingFinite.lean) records the required identities. One must justify the singular test limits, recover a representative with the regularity needed for testing the limit equation against the solution, and pass the terminal trace. Space-time weak convergence alone does not prescribe the value at $T$.

**Independent check.** [Article.all_positive_levels](KacLandau/HierarchyAllLevels.lean) applies the collision-walk variance estimate to the signed dual. For any sequence $r_N>0$, even one growing with $N$, the squared spatial $L^2$ norm of $\sqrt{\binom N{r_N}}\,C_{N,r_N}$ tends uniformly to zero on $[0,T]$. The convention is zero when $r_N>N$. This proof uses the hypotheses of the existing duality theorem and bypasses the identification problem.

## Section 1.2. The particle system

1. [WienerExtension.lean](KacLandau/WienerExtension.lean) extends the consistent finite-dimensional Gaussian laws to a probability measure on paths. [Wiener.lean](KacLandau/Wiener.lean) constructs a continuous modification using fourth moments and nested grids. [SDE.iid_source](KacLandau/SDEInitial.lean) places the product initial data and all independent Brownian paths on a common probability space. Reversing an edge negates its increment.
2. [SDECoefficients.lean](KacLandau/SDECoefficients.lean) verifies the positive semidefinite square root and its covariance. [SDE.generator_eq_master](KacLandau/SDEGenerator.lean) identifies the generator with the Cartesian master operator, with drift factor $2/N$ and noise factor $\sqrt{2/N}$.
3. [Article.sde](KacLandau/SDE.lean) assumes [ItoExpansion](KacLandau/SDEIto.lean), the one-time densities, their uniform essential bound and product initial law. The expansion includes continuity, independence of future increments from the current state, integrability and the $L^1$ Itô formula via left sums for compactly supported $C^2$ tests. The conclusions are the coordinate equations in probability at fixed times, simultaneous pathwise conservation of momentum and energy, and the integrated weak master equation.

[Single-particle solutions](KacLandau/SDEExamples.lean) allow arbitrary initial density. [SDE.random_diagonal](KacLandau/SDEInitial.lean) gives any number of particles sharing the same random velocity. General interacting trajectories from independent initial velocities for $N\ge2$ and the corresponding Itô formula have yet to be constructed.

## Appendix A. Viscosity and entropy

### Initial density

The displayed initial regularization in v2 contains an additive $\varepsilon$ throughout the ball of radius $1/\varepsilon$. For every nonnegative mollified core the resulting mass satisfies

$$
\int f_{0,\varepsilon}(v)\,dv \;\ge\; |B_1|\,\varepsilon^{-2}.
$$

[Appendix.printed_mass_obstruction](KacLandau/AppendixInitialMass.lean) proves divergence. [Appendix.initial_regularization](KacLandau/AppendixInitial.lean) instead normalizes a smooth nonnegative compact core plus a small Maxwellian. It proves a uniform upper bound, two-sided Gaussian bounds with constants depending on the approximation, and $L^1$ convergence of each tensor power.

### From classical solutions to weak solutions

- [Barrier.proposition_A_1](KacLandau/BarrierAppendix.lean) gives positivity, the upper bound and mass conservation. [Comparison](KacLandau/BarrierComparison.lean) gives classical uniqueness. The [strict barrier](KacLandau/BarrierMaximum.lean) uses $(6N\varepsilon+1)t$ since $\Delta\sum_i |v_i|^2=6N$. For unit mass, [energy](KacLandau/BarrierEnergy.lean) increases by $6N\varepsilon t$.
- [Barrier.regularized_lOne](KacLandau/Viscosity.lean) proves strong $L^1$ convergence of the varying generator tests, including at $\gamma=-3$. [ViscosityCompact.lean](KacLandau/ViscosityCompact.lean) uses a common weak $L^2$ subnet and radial tests to preserve mass. [ViscosityLimit.lean](KacLandau/ViscosityLimit.lean) passes to the integrated equation, with uniform convergence in time against every fixed $L^1$ test.
- [Appendix.weak_from_classical](KacLandau/AppendixInitialLimit.lean) combines the construction for bounded initial densities given classical solvability for the viscous problems with smooth Gaussian-bounded data. [Barrier.Approximation.converges](KacLandau/AppendixConstruction.lean) upgrades convergence to the entire sequence given uniqueness of the limiting integrated weak solution.
- [IntegratedWeak.momentum_energy_law](KacLandau/AppendixInvariants.lean) proves conservation of the joint law of momentum and energy for any integrated weak solution. Expectations follow under the moment hypotheses. This argument uses energy cutoffs and characteristic functions.

### Entropy

[Barrier.Entropy.production_eq_root](KacLandau/AppendixSquareRoot.lean) proves for positive regular densities that $F(D\log F)^{\otimes2}=4(D\sqrt F)^{\otimes2}$ after contraction with the diffusion matrix. Here $D=\nabla_i-\nabla_j$. The ordered-pair normalization $1/(2N)$ on the logarithmic form therefore corresponds to $4/(2N)$ on the square-root form.

[EntropyLower.lean](KacLandau/EntropyLower.lean) treats entropy under energy convergence. [BarrierEntropyLimit.lean](KacLandau/BarrierEntropyLimit.lean) treats dissipation by dual tests and monotone exhaustion. [Barrier.Entropy.classical_entropy](KacLandau/BarrierEntropyEnergy.lean) combines the bounds under the regularized entropy balance, the listed regularity and convergence assumptions, and initial entropy and energy convergence.

**Remaining analytic inputs.** The classical existence theorem for the truncated equation, general weak uniqueness, the regularized entropy balance, the initial entropy and energy limits for the chosen approximants, the identification of the limiting variational dissipation with the weak square-root gradient formula, and monotonicity of Fisher information are not proved here. The [existence theorem based on collision approximations](KacLandau/Article.lean) is independent of these inputs.
