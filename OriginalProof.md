# The hierarchy, particle dynamics and Appendix A

This guide follows [Feng and Wang, arXiv:2506.14309v2](https://arxiv.org/html/2506.14309v2). The [input record](audit/inputs.json) identifies the TeX source. It has one appendix, **Well-posedness of the Master Equation**. The names below omit the prefix `KacLandau`. In the hierarchy section `Bridge` abbreviates `KacLandau.Hierarchy.Bridge`. See the [printed theorem types](audit/statements.log) for exact quantifiers.

**Scope.** [Theorem 1.1](KacLandau/HierarchyDirectArticle.lean) follows from the finite hierarchy, identification of its limit and the direct gradient estimate in Lemma 4.5. [Article.sde_exists](KacLandau/SDEMeshArticle.lean) constructs the joint particle and noise system. [Appendix.product_classical](KacLandau/AppendixProductClassical.lean) constructs the viscous solutions and proves convergence to the unique master law. [Joint Fisher information](#joint-fisher-information) explains which regularization is used for each estimate. The main convergence results of §1.3 also have a [separate proof](ProofMap.md).

## Sections 2 and 4. Correlations

| Paper | Lean result | What the proof establishes |
| --- | --- | --- |
| Lemma 2.5 | [Hierarchy.Compactness.lemma_2_5](KacLandau/HierarchyCompactLimit.lean) | One strictly increasing subsequence works at all levels for both normalizations and all admissible mixed tests. It takes bounded symmetric observables with jointly measurable weighted representatives. |
| Lemma 4.1 | [Hierarchy.finite_hierarchy](KacLandau/HierarchyPairs.lean) | Differentiates actual marginal and cumulant pairings of a backward representative. The spatial tests are products of $C^2$ probability densities with rapid decay through order two. |
| Lemma 4.2 | [Hierarchy.contrast_rhs](KacLandau/HierarchyFinite.lean) and [Hierarchy.external_kernel](KacLandau/HierarchyKernel.lean) | Inclusion–exclusion gives four groups, with the one- and two-label deletions counted explicitly. The hidden pair block equals the averaged ordered kernel pairing. |
| Lemma 4.2 | [Rows.split and Rows.fourteen](KacLandau/HierarchyInsert.lean) | Two distinguished hidden labels and a centered table of marginal contractions give the fourteen terms, including both orders of a double deletion. |
| Corollary 4.3 | [Rows.adjoint_terms](KacLandau/HierarchyAdjointLimit.lean) and [Rows.endpoint_ramps](KacLandau/HierarchyIntegralTrace.lean) | Passes each integral to the limit against the weighted adjoint and proves time integrability and convergence of the terminal ramp tests. The assumptions on mixed-test convergence, boundedness and symmetric slices are explicit. |
| Lemma 4.4 | [Hierarchy.lemma_4_4 and terminal_l2](KacLandau/HierarchyTerminalLimit.lean) | Computes the rescaled terminal statistic, including level zero, and proves uniform and spatial $L^2$ convergence. |
| Lemma 4.5 | [Direct.projected](KacLandau/HierarchyDirectSign.lean) and [Direct.unique](KacLandau/HierarchyDirectUnique.lean) | The two gradient terms have nonnegative sum in the signed limit. Symmetric distributional solutions with the uniform weighted bound and zero terminal data vanish at every level. |
| Proposition 2.3 | [Article.proposition_2_3_hierarchy](KacLandau/HierarchyIdentifyWeakStarArticle.lean) | Both weak-star limits follow from the finite equations, extraction and uniqueness. |
| Theorem 1.1 | [Article.theorem_1_1_hierarchy](KacLandau/HierarchyDirectArticle.lean) | Weak propagation of chaos follows by integrating the order-zero equation up to the terminal time. |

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

[Bridge.projection_limit](KacLandau/HierarchyProjectionSequence.lean) chooses one system per level before extracting the subsequence. Write $P_j$ for the projection, $u$ for a level of the limit and $\rho_t=f_t^{\otimes n}$. The result includes

$$
\|u(t)-P_j u(t)\|_{L^2(\rho_t)}^2\longrightarrow 0
\quad\text{for almost every }t,\qquad
\int_{\delta_j}^T\|u(t)-P_j u(t)\|_{L^2(\rho_t)}^2\,dt \longrightarrow 0 .
$$

1. [Strict positivity](KacLandau/HierarchyPositive.lean) follows from comparison with a subsolution of the form $C e^{-L(t-s)}(r+b(t-s)-|x-z|^2)^2$ inside an expanding ball. The initial ball lies in a set of positive density at time $s>0$. [Ellipticity and upper bounds](KacLandau/HierarchyPositiveBounds.lean) on a compact cylinder give a strict inequality at any possible positive maximum of the difference. This argument is used to build test spaces and requires no bound below at infinity.
2. [Product paths](KacLandau/HierarchyProductPaths.lean) send a compactly supported smooth product $g$ to $g/\sqrt{\rho_t}$ in $L^2(dv)$. The space of continuous paths on positive times with the compact-open topology is second countable. [A countable independent subsystem](KacLandau/HierarchyProductBasis.lean) has dense span on every slice. Linear dependence at one time would imply dependence of the numerators, hence dependence at every time. This proves [Gram invertibility](KacLandau/HierarchyProductIndependent.lean) on each strip.
3. Best approximation and the bound on the lifted slices give [almost-everywhere](KacLandau/HierarchyProductDensity.lean) and [integrated](KacLandau/HierarchyProjectionIntegral.lean) convergence. Extending the projections by zero before the strip preserves the slice bound. [Bridge.projection_terms](KacLandau/HierarchyProjectionMixed.lean) passes all fourteen contractions to the limit for fixed admissible fields. Each level may be left unchanged or projected.

### Moving tests in the projected energy

[Bridge.projected_energy_limit](KacLandau/HierarchyKernelLimits.lean) applies directly to the limits extracted from the finite hierarchy. At a positive level $n$, write $u=\bar C_n$, $d=\bar C_{n+2}$, $u_j=P_j u$ and $E_n(t)=\|u(t)\|_{L^2(\rho_t)}^2$. Let $S_t(u)$ denote the ordered same-level kernel term and $H_t(u,d)$ the higher-level term, before multiplication by the combinatorial factors. The [two difference estimates](KacLandau/HierarchyKernelContinuity.lean) are

$
\begin{aligned}
 |S_t(u)-S_t(u_j)| &\le \Lambda_f(t)(\|u\|+\|u_j\|)\|u-u_j\|,\\
 |H_t(u,d)-H_t(u_j,d)| &\le \Lambda_f(t)\|d\|\|u-u_j\|.
\end{aligned}
$

The norms use the product law at the indicated level and time. Both slots vary in the first line. The second line keeps $d$ fixed. [Measurability](KacLandau/HierarchyKernelMeas.lean), the uniform slice bound and integrability of $\Lambda_f$ give [strong $L^1(0,T)$ convergence](KacLandau/HierarchyKernelProjection.lean) in both lines.

Write $K_t(u,d)=nS_t(u)+\sqrt{(n+1)(n+2)}H_t(u,d)$. The sum $D_j$ of the projected Dirichlet form and the **signed** discrepancy is integrable on each projection strip. For almost every $t>0$ the [projected identity](KacLandau/HierarchyKernelDifferential.lean) gives

$
\lim_{j\to\infty}\int_t^T D_j(s)\,ds
=-\tfrac12 E_n(t)-\int_t^T K_s(u,d)\,ds .
$

[Bridge.vanish_of_sign](KacLandau/HierarchyKernelSign.lean) proves that nonnegativity of this limit at every positive level suffices for uniqueness with zero terminal data at those levels. The criterion allows the error to approach zero from below along arbitrarily large indices depending on $t$. It needs no separate limits of the two summands of $D_j$.

### Other sufficient conditions for uniqueness

* [Bridge.strip_uniqueness](KacLandau/HierarchyEnergyUniqueness.lean) covers the weak variational class specified by [WeakStrip](KacLandau/HierarchyEnergyForm.lean). On each positive strip the lifted state belongs to $L^2_t V$ and the tested equation with zero terminal data has a common rate in $L^2_t V'$. The spatial form uses the two gradient terms, the ordered kernel and the skew transport term. The test space may depend on the level and the strip. [The one-sided chain rule](KacLandau/HierarchyEnergyDual.lean) uses the square norm of a difference to bound forward energy increments by increments paired against a frozen test. Adding a primitive of the squared dual norm gives an integrable lower bound. Clipping above and passing to the limit gives the tail inequality, including at the terminal boundary. No continuity or differentiability of the energy is assumed. The positive-level result also allows a nonzero zeroth level.
* [Bridge.Exhaustive.approximates](KacLandau/HierarchyProjectionGraph.lean) gives a sufficient spatial condition. If the actual and projected pairings have the [same adjoint](KacLandau/HierarchyProjectionAdjoint.lean) $J_j$ and the same additive higher-level term, the integral of the negative discrepancy is at most $\|J_j\|_{L^2(dt\,\rho_t)}\|u-P_j u\|_{L^2(dt\,\rho_t)}$ on the strip. A uniform bound on the first factor then suffices. The hypotheses include measurability of both pairings.

### Distributional uniqueness in Lemma 4.5

[Physical.Distributional.unique](KacLandau/HierarchyPhysicalUniqueness.lean) proves that for every $n\ge0$, $\bar C_n(t)=0$ almost everywhere under $f_t^{\otimes n}$ for almost every $t\in[0,T]$. The reference solution satisfies the smoothness, initial Fisher and moment hypotheses used throughout. For the hierarchy, the inputs are joint measurability, a common bound on the weighted $L^2$ norms, the [distributional equations](KacLandau/HierarchyPhysicalEquation.lean) with zero terminal pairing at every positive level, and the [scalar equation](KacLandau/HierarchyChargeZero.lean) with zero terminal pairing. The positive-level theorem allows any zeroth level. No derivative or energy inequality for the unknowns is assumed.

Write $u=\bar C_n$, $\rho=f_t^{\otimes n}$, $A=a*f_t$ and $B=b*f_t$. In each slot the local operator on the right of the backward equation is $-A:D^2u-2B\cdot\nabla u$. Its distributional form is $-\partial_{ij}(A_{ij}u)+(\operatorname{div}B)u$, with summation over the spatial indices. The remaining terms give the [ordered source](KacLandau/HierarchyChargeSource.lean) $S_t$. For each $\psi\in C_c^2$, the time derivative of $\int u\psi$ is tested with the spatial expression

$$
Z_\psi(t) = S_t(\psi/\rho) +
\sum_{i=1}^n \int u\big[(\operatorname{div}B)(v^i)\psi
    - A(v^i):D_i^2\psi\big]\,dv^{[n]} .
$$

The quotient accounts for the moving measure in $S_t$. The time tests are $(t-r)_+\eta(t)$, where $\eta$ is absolutely continuous with bounded derivative and vanishes near zero. They may be nonzero at $T$. The [ramp identity](KacLandau/HierarchyTrace.lean) implements the terminal condition. The solution is only determined up to null sets of times.

The proof uses a second integration by parts in the exchanged velocity to justify testing at this regularity.

1. [The mixed marginal identity](KacLandau/MarginalIdentity.lean) allows different factors in the two slots. [The adjoint identity](KacLandau/HierarchyChargeMarginal.lean) leaves a charge term $\operatorname{div} b*(f_t u)$, a time score pairing and a directed Hessian pairing. The [weighted Schur estimate](KacLandau/HierarchyChargeSchur.lean) is uniform in the smoothing parameter, including at $\gamma=-3$. Smooth compact approximation gives [ordinary convergence against all weighted $L^2$ tests](KacLandau/HierarchyPhysicalDenseSpatial.lean) to the [bilinear extension](KacLandau/HierarchyChargeForm.lean). The integral sums over all insertion slots. The measure-preserving permutations put the incoming velocities in the positions of the original equation, allowing nonsymmetric tests.
2. [Linearity](KacLandau/HierarchyPhysicalLinear.lean) and the [operator bound](KacLandau/HierarchyPhysicalPrice.lean) give a [Riesz representative](KacLandau/HierarchyPhysicalSpace.lean) for the source on each good slice. After multiplication by $\sqrt\rho$ the Hilbert space is fixed. [Weak measurability](KacLandau/HierarchyPhysicalTime.lean) gives a [jointly measurable version](KacLandau/HierarchyPhysicalRiesz.lean) with the [correct pairings](KacLandau/HierarchyPhysicalRepresentation.lean). Testing with [truncations](KacLandau/HierarchyPhysicalDual.lean) yields the [space-time square bound](KacLandau/HierarchyPhysicalForce.lean).
3. [Positive-time localization](KacLandau/HierarchyPhysicalLift.lean) removes the moving weight on compact sets. [Continuity of the coefficients](KacLandau/HierarchyPhysicalBound.lean), their [bounded elliptic extensions](KacLandau/HierarchyPhysicalExt.lean) and [the moving density test](KacLandau/HierarchyPhysicalProbe.lean) supply the regularity used in the proof. [Weak.localize](KacLandau/HierarchyPhysicalSystem.lean) constructs the [local cylinders](KacLandau/HierarchyChargeCylinder.lean).
4. [Spatial localization](KacLandau/HierarchyMollLocalize.lean) computes the two extra cutoff terms. The [commutator estimate](KacLandau/HierarchyMollKernel.lean) and [time-integrated estimate](KacLandau/HierarchyMollEnergy.lean) bound the mollified gradients on each cylinder. They converge [strongly in local $L^2$](KacLandau/HierarchyMollDerivative.lean). The [convex chain rule](KacLandau/HierarchyMollIdentity.lean) retains a nonnegative diffusion term.
5. For a spatial cutoff $\chi_k$, let $r_k=1/(k+1)$ and $\beta_k(x)=x^2/(1+\sqrt{1+r_k x^2})$. Then $|\beta'_k(x)|\le |x|$ and $\sqrt{r_k}\,\beta_k(x)\le |x|$. [The tensor adjoint computation](KacLandau/HierarchyChargeTensor.lean) cancels the derivative of $\rho$ against the terms without cutoff derivatives. The remaining [boundary integral](KacLandau/HierarchyChargeSmall.lean) is bounded by $\sqrt{r_k}W(t)$ for one integrable $W$ at each level. This uses the full weighted dissipation of the reference solution.
6. The [source estimate](KacLandau/HierarchyChargeSource.lean) applies to $w=\chi_k\beta'_k(u)$. The [tail inequality](KacLandau/HierarchyChargeInequality.lean) has coefficients $3n+2$ and $n+2$ for the two squared norms, with an [integrable rate](KacLandau/HierarchyChargeRate.lean) that also accounts for the exchange charge. The generating function argument gives positive-level uniqueness. The vanishing of level two forces the rate of the zeroth equation to vanish. Recovery from the scalar ramp tests finishes the proof.

### Direct gradient estimate and identification of the weak limit

The direct proof uses the symmetry invoked in §4. [Identify.symmetric](KacLandau/HierarchyDirectSymmetry.lean) obtains it by testing the extracted limit against permuted functions. There is no gradient assumption on the limit. The earlier [Distributional.unique](KacLandau/HierarchyPhysicalUniqueness.lean) remains available without a symmetry hypothesis.

1. [Rows at a fixed time](KacLandau/HierarchyIdentifyRate.lean) are identified using the ordered pair operator, the mixed marginal identity and the score cancellation. The result is [a product-test equation](KacLandau/HierarchyIdentifyProduct.lean). [A product mollifier](KacLandau/HierarchyDirectDensity.lean) moves derivatives onto the tests and extends the spatial identity to arbitrary compactly supported $C^2$ functions. [Time localization](KacLandau/HierarchyDirectEquation.lean) yields the distributional equation. [Identify.extracted](KacLandau/HierarchyIdentifyLimit.lean) gives this equation, the scalar terminal relation and the local projection identities on the same subsequence. [Identify.cluster_equation](KacLandau/HierarchyIdentifyWeakStarLimit.lean) also applies to any given extraction satisfying the finite bounds.
2. Fix the spectator velocities and write $D(v)$ for the gradient in the active slot. [Two integrations by parts](KacLandau/HierarchyDirectCancel.lean) express the nonlocal contribution as the negative of the ordered cross term. The score contributions cancel. For $A=a(v-w)$, positivity gives $2D(v)^T A D(w)\le D(v)^T A D(v)+D(w)^T A D(w)$. [Interchanging the two velocities](KacLandau/HierarchyDirectYoung.lean) gives equal diagonal integrals. [Integrating the spectators](KacLandau/HierarchyDirectSlot.lean) proves the required sign in each slot.
3. Apply the estimate to $\chi_k\beta'_k(u)$ and keep the factor $\chi_k\beta''_k(u)$ in the local Dirichlet integral. [The weak-gradient limit](KacLandau/HierarchyDirectWeakSign.lean) uses strong $L^2$ approximation on the cylinder. [The exact balance](KacLandau/HierarchyDirectBalance.lean) retains the heat term. [The cutoff error](KacLandau/HierarchyDirectDiscount.lean) is bounded by a constant times $r_k+\sqrt{r_k}$ before division by $1+\sqrt{r_k}$. [Relabelling](KacLandau/HierarchyDirectSource.lean) leaves precisely the two interactions $K_t$ above.
4. [A one-sided integral limit](KacLandau/HierarchyDirectUpper.lean) and [right time averages](KacLandau/HierarchyDirectRight.lean) give $0\le -E_n(t)/2-\int_t^T K_s\,ds$ for almost every $t$. [Direct.projected](KacLandau/HierarchyDirectSign.lean) identifies this as the nonnegative limit of the signed projected integrals **before** uniqueness. The generating function argument now applies. [Direct.unique](KacLandau/HierarchyDirectUnique.lean) includes the scalar equation at zero terminal value.

For the actual terminal statistic the scalar value is $(\int\varphi f_T)^k$. [Identify.weak_convergence and representative](KacLandau/HierarchyIdentifySequence.lean) identify all bounded clusters with the same smooth representative and prove the strong terminal trace. [Proposition 2.3](KacLandau/HierarchyIdentifyWeakStarArticle.lean) follows for both requested normalizations. To obtain [Theorem 1.1](KacLandau/HierarchyDirectArticle.lean), [integrate the finite order-zero equation](KacLandau/HierarchyDirectEndpoint.lean) from $0$ to $T$. The [fourteen rescaled limits](KacLandau/HierarchyDirectDual.lean) make the difference between the product expectation and the marginal expectation tend to zero. This argument requires no concentration estimate.

[Kernel replay](audit/Replay.lean) checks that the identification precedes uniqueness, that the projected sign uses the two gradient terms and that the proof of Theorem 1.1 uses the finite identity and all fourteen limits.

[Hierarchy.hierarchy_integrals](KacLandau/HierarchyIntegrals.lean) gives a smooth representative and a strong terminal trace by a separate argument using [collision concentration](KacLandau/BackwardVariance.lean) under the hypotheses of the main duality theorem.

**Independent check.** [Article.all_positive_levels](KacLandau/HierarchyAllLevels.lean) applies the collision-walk variance estimate to the signed dual. For any sequence $r_N>0$, even one growing with $N$, the squared spatial $L^2$ norm of $\sqrt{\binom N{r_N}}\,C_{N,r_N}$ tends uniformly to zero on $[0,T]$. The convention is zero when $r_N>N$. This proof uses the hypotheses of the existing duality theorem independently of the hierarchy argument.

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

### Joint filtration and the SDE

[Article.sde_exists](KacLandau/SDEMeshArticle.lean) constructs a [ParticleSystem](KacLandau/SDEMeshSystem.lean) for every $n$, $T>0$, $-3\le\gamma\le1$ and bounded product initial density $P^{\otimes n}$. The theorem supplies the Itô expansion and the master equation for the same process. It is a weak existence result. It makes no assertion of pathwise uniqueness.

1. [A maximal inequality](KacLandau/SDEJointMaximal.lean) and [almost sure uniform approximation](KacLandau/SDEJointLimit.lean) give a [continuous modification](KacLandau/SDEJointContinuous.lean) of the completed channels. The [joint filtration](KacLandau/SDEJointFiltration.lean) uses the particle and auxiliary Wiener histories with measurable null modifications. Both the particle process and the chosen channels are adapted.
2. The conditional first and second moments apply to every linear combination of the channels. [The scalar Lévy argument](KacLandau/SDEMeshLevyCharacteristic.lean) uses deterministic partitions, a Taylor estimate and a bound on the discrete martingale transform to prove the conditional characteristic function. For an event $B$ in the joint past at $s$, the integral over $B$ of $\exp(i\theta\cdot(Y_t-Y_s))$ is $\mathbb P(B)\exp(-|\theta|^2(t-s)/2)$.
3. [Vector identification](KacLandau/SDEMeshVector.lean) gives the product Gaussian law and independence from the joint past. [Path laws](KacLandau/SDEJointGridLaw.lean) and [time shifts](KacLandau/SDEJointShift.lean) give independence for the entire future increment process. The [ordered array](KacLandau/SDEJointArray.lean) is antisymmetric, vanishes on the diagonal and has independent three-dimensional Brownian paths above the diagonal. The full driving path is independent of the initial velocities.
4. [Simple predictable integrands](KacLandau/SDEMeshSimple.lean) identify the gain on each interval. Closure, coefficient approximation and the density bound yield [$L^2$ convergence for compact tests](KacLandau/SDEMeshCompact.lean). [Removing the energy cutoffs](KacLandau/SDEMeshLocalization.lean) gives convergence in probability for $C^2$ tests. For each fixed time and velocity coordinate the [ordered left sums](KacLandau/SDEMeshOrdered.lean) converge in probability to the velocity increment minus the integrated drift. The theorem gives a continuous version of these limits, local integrability of the drift and local square integrability of the noise coefficient. It does not assert almost sure convergence of the full sequence of sums.

[Article.sde_family](KacLandau/ParticleRealization.lean) relates these laws to the uniform chaos theorems and proves equality with any bounded integrated solution at each time.

## Appendix A. Viscosity and entropy

### Initial density

The displayed initial regularization in v2 contains an additive $\varepsilon$ throughout the ball of radius $1/\varepsilon$. For every nonnegative mollified core the resulting mass satisfies

$$
\int f_{0,\varepsilon}(v)\,dv \;\ge\; |B_1|\,\varepsilon^{-2}.
$$

[Appendix.printed_mass_obstruction](KacLandau/AppendixInitialMass.lean) proves divergence. [Appendix.initial_regularization](KacLandau/AppendixInitial.lean) instead normalizes a smooth nonnegative compact core plus a small Maxwellian. It proves a uniform upper bound, two-sided Gaussian bounds with constants depending on the approximation, and $L^1$ convergence of each tensor power.

### Positive viscosity and strong convergence

[Appendix.strong_viscous](KacLandau/ParabolicExistence.lean) constructs a law for every $\varepsilon>0$, $-3\le\gamma\le1$, and every bounded probability density on configuration space, including correlated data. The generator uses the cutoff in Appendix A. The construction [combines reversible collision steps and Cartesian jumps](KacLandau/ParabolicWalk.lean). It gives the integrated equation on every finite interval and the initial density cap. For data between two multiples of the equilibrium Gaussian, [strong_gaussian](KacLandau/ParabolicExistence.lean) propagates both inequalities with the heat variance $1+2\varepsilon t$.

The [initial trace](KacLandau/ParabolicInitial.lean) is strong in $L^2$. At positive times the solution is [smooth as an $L^2$-valued function of time](KacLandau/ParabolicStrong.lean). If $M$ bounds the initial density, then

$$
\|\partial_t^r F_\varepsilon(t)\|_2\le (2r/t)^r\sqrt M .
$$

[Parabolic.Powers](KacLandau/ParabolicPowers.lean) identifies each derivative with the corresponding distributional power of the generator on smooth compact tests. [The fixed-data limit](KacLandau/ParabolicConvergence.lean) and [the product-data limit](KacLandau/ParabolicProduct.lean) both give strong $L^1$ and $L^2$ convergence, uniform on $[0,T]$. The latter uses $Q_{\lfloor\varepsilon^{-1}\rfloor}^{\otimes n}$, with the corrected smooth initial approximations.

[Appendix.classical_viscous, classical_bounded and classical_solvability](KacLandau/ParabolicSpaceSolvability.lean) apply in every particle dimension. For an essentially bounded initial density the solution is smooth in space at positive times and attains its initial value strongly in $L^2$. The initial density may vanish and may have correlations. For smooth bounded data the solution, first spatial derivatives and generator are jointly continuous up to time zero. Classical uniqueness follows by comparison.

The proof uses a [localized elliptic estimate](KacLandau/ParabolicSpaceEstimate.lean) and [differentiation of the equation](KacLandau/ParabolicSpaceDifferentiate.lean) to obtain all spatial Sobolev orders for the powers of the generator. [Sobolev embedding](KacLandau/ParabolicSpaceEmbedding.lean) gives pointwise representatives. [A short-time expansion](KacLandau/ParabolicSpaceRemainder.lean) and [difference quotients at time zero](KacLandau/ParabolicSpaceInitial.lean) recover the initial gradient and generator. For data between Gaussian bounds, [enhanced_gaussian](KacLandau/ParabolicSpaceGaussian.lean) supplies strict positivity and Gaussian estimates for all positive times.

[Appendix.product_classical](KacLandau/AppendixProductClassical.lean) chooses one family of smooth one-particle densities before choosing $n$, $\gamma$ or $T$. It proves classical existence, the cap, symmetry, convergence for real $\varepsilon\downarrow0$ and Fisher monotonicity of the limiting law. [Appendix.classical_entropy_limit](KacLandau/ParabolicSpaceLimit.lean) gives the classical balances, the lower bound on the limiting dissipation and the entropy inequality on all subintervals for bounded finite-energy data.

### From classical solutions to weak solutions

- [Barrier.proposition_A_1](KacLandau/BarrierAppendix.lean) gives nonnegativity, the upper bound and mass conservation. [Comparison](KacLandau/BarrierComparison.lean) gives classical uniqueness. The [strict barrier](KacLandau/BarrierMaximum.lean) uses $(6N\varepsilon+1)t$ since $\Delta\sum_i |v_i|^2=6N$. For unit mass and finite initial energy, [energy](KacLandau/BarrierEnergy.lean) increases by $6N\varepsilon t$.
- [Barrier.Sizes.regularized_lOne](KacLandau/Viscosity.lean) proves strong $L^1$ convergence of the generators applied to each fixed test, including at $\gamma=-3$. This permits the varying test in the weak equation. [Viscous.compact](KacLandau/ViscosityCompact.lean) uses a common weak $L^2$ subnet. Radial tests recover the mass at every time. [Viscous.exists_limit](KacLandau/ViscosityLimit.lean) passes to the integrated equation along this subnet for any sequence of viscosities in $(0,1]$ tending to zero.
- [Barrier.continuum_limit](KacLandau/AppendixContinuum.lean) gives the limit as a real parameter $\varepsilon\downarrow 0$. A failure of uniform convergence would give a sequence of parameters and times with an error bounded away from zero. Compactness along that sequence and uniqueness at each time contradict this bound. [Energy cutoffs](KacLandau/AppendixNextConvergence.lean) extend the result from integrable tests to all bounded measurable tests. The convergence for each fixed test is uniform on $[0,T]$. The viscous initial laws may be correlated.
- [Appendix.classical_continuum_limit](KacLandau/AppendixContinuum.lean) starts from a given family of classical solutions. It derives the uniform cap and the probability laws by the maximum principle and conservation of mass. [Appendix.product_continuum](KacLandau/AppendixProductLimit.lean) takes bounded product data, $-3\le\gamma\le1$, $T>0$ and [ClassicalSolvability](KacLandau/AppendixInitialLimit.lean) for the regularized operators. Only the initial approximation uses an integer index $\lfloor 1/\varepsilon\rfloor$. The equation uses the real parameter $\varepsilon$ for both the viscosity and the cutoff scale. All tensor powers of the initial approximations converge in $L^1$.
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

### Direct weak uniqueness and entropy production

[IntegratedWeak.same_density](KacLandau/AppendixNextUnique.lean) proves equality of any two bounded integrated weak solutions with the same datum, almost everywhere in space at **each** time of the closed interval. [Appendix.well_posed](KacLandau/AppendixNextUnique.lean) combines this result with existence by collision approximation. It applies to any bounded probability density on configuration space, including correlated data, without an energy moment for uniqueness.

The formal proof supplies the following details for the energy argument.

1. A radial mollifier commutes with the angular derivatives. Away from collision sets, the [coefficient commutator](KacLandau/AppendixNextCommute.lean) converges in $L^1$. This gives a [local quadratic estimate](KacLandau/AppendixNextPatch.lean) for the difference of the two solutions.
2. Cut off in total energy and near each collision set. At the Coulomb endpoint one transition layer need only have bounded cost. Averaging [disjoint transition regions](KacLandau/AppendixNextAverage.lean) makes the derivative cost tend to zero. Removing the cutoffs forces the difference to vanish.
3. For finite-energy initial data, [the entropy test](KacLandau/AppendixNextProduction.lean) uses a positive offset after mollification. [The localized inequality](KacLandau/AppendixNextLocalH.lean) and [removal of the cutoffs and offset](KacLandau/AppendixNextRemoval.lean) bound the action of every admissible step field. Restarting and taking the supremum give [IntegratedWeak.entropy_with_dissipation](KacLandau/AppendixNextDissipation.lean).
4. [IntegratedWeak.projected_dissipation](KacLandau/AppendixNextDissipation.lean) gives a single family of projected square-root gradients for all $0\le s\le t\le T$, with integrated Cartesian production on $(s,t]$ at most $H(G_s)-H(G_t)$. [Entropy rigidity](KacLandau/EntropyRootRigidity.lean) identifies stationary solutions in the specified class.

### Joint Fisher information

[Joint Fisher information](KacLandau/JointFisherBasic.lean) uses the supremum of the integrals of $2\operatorname{div}\psi-|\psi|^2$ against the joint law over compactly supported $C^1$ vector fields. The definition allows infinity. [The weak score representation](KacLandau/JointFisherRepresentation.lean), [identification for $C^2$ densities](KacLandau/JointFisherClassical.lean) and [tensor additivity](KacLandau/JointFisherTensor.lean) relate it to the usual integral.

[IntegratedWeak.jointFisher_antitone_exchangeable](KacLandau/JointFullWeak.lean) proves that the joint Fisher information decreases on $[0,T]$ for every $-3\le\gamma\le1$, including $\gamma=-3$. It assumes a bounded integrated weak solution with an exchangeable initial law. The initial density can vanish, the particles may be correlated and the initial information may be infinite. Exchangeability is used for the angular estimate. The [Maxwell case](KacLandau/JointFisherMaxwell.lean) also holds for nonsymmetric data.

1. A transposition acts as a sign change of the relative velocity. [The angular spectral estimate](KacLandau/JointFullSector.lean) splits the even functions according to their parity under two half-turns. The resulting bound with constant four gives [coercivity](KacLandau/JointFullCoercivity.lean) after passing through the square root. [Pairwise differentiation](KacLandau/JointFullDerivative.lean) and [localization in energy](KacLandau/JointFullMonotone.lean) yield the sign of the full Fisher variation.
2. For the Fisher argument use the angular frequency
   $$\omega_\varepsilon(r)=\left(\frac{r^2+\varepsilon^2}{1+\varepsilon^2 r^2}\right)^{\gamma/2},\qquad 0<\varepsilon\le1.$$
   It is smooth, bounded at fixed $\varepsilon$ and positive. The [slope calculation](KacLandau/JointFullSoftSlope.lean) covers the full parameter range. [Full.soft_trajectory](KacLandau/JointFullExistence.lean) constructs the classical flow and proves monotonicity, including the initial endpoint.
3. For general joint data, use a squared energy cutoff, convolution and a Gaussian component. [The approximation](KacLandau/JointRecoveryExact.lean) recovers the exact initial information and [preserves exchangeability](KacLandau/JointRecoverySymmetry.lean). [Convergence of the generators](KacLandau/JointRecoveryGenerator.lean) and [weak compactness](KacLandau/JointRecoveryLimit.lean) give an integrated solution. [Uniqueness identifies the limit](KacLandau/JointFullTransfer.lean) with the given solution. Lower semicontinuity at the later time, recovery at the earlier time and restarting give the inequality for every pair of times.

For product data [IntegratedWeak.jointScore and Article.jointFisher](KacLandau/JointFullArticle.lean) give the upper bound $n\int |p|^2 f_0$ with the initial one-particle weak score $p$. At finite information [Recovery.weak_root](KacLandau/JointRecoveryRoot.lean) proves $I(R)=4\int |\nabla\sqrt R|^2$ with **all** Cartesian directions. [IntegratedWeak.entropy_and_jointFisher](KacLandau/AppendixJoint.lean) gives the entropy and Fisher inequalities for the same weak solution.

**Cutoff obstruction.** [Carrillo and Guo, Lemma 2.3 and the discussion of (2.19)](https://arxiv.org/pdf/2502.18606) use a bound on $r|a'(r)|/a(r)$. For the radial eigenvalue $a_\varepsilon(r)=r^{\gamma+2}\chi(r/\varepsilon)$, [cutoff_slope_impossible](KacLandau/FisherCutoff.lean) rules out any finite bound, even if the quotient is checked only where $a_\varepsilon>0$. The cross-multiplied inequality would propagate the zero at $\varepsilon$ to $2\varepsilon$. The slope obstruction alone gives no sign for the Fisher variation.

The classical solvability, entropy and viscosity-limit theorems use the original spatial cutoff. The positive frequency above enters the proof of Fisher monotonicity for the weak master law. Both approximation procedures converge to the same unique weak solution.

### Fixed positive viscosity

**The hard cutoff can increase joint Fisher information.** In [Appendix.hard_cutoff_amplification](KacLandau/HardCounterexample.lean), take $N=2$, $\gamma=-3$ and the fixed profile $\chi(r)=\operatorname{smoothTransition}(r-1)$. For each $D>0$ there is $\varepsilon_D>0$ such that for every $0<\varepsilon<\varepsilon_D$ there are a smooth probability density $Q$, a positive exchangeable classical solution $F$ starting from $Q^{\otimes 2}$ and a time $0<t<\varepsilon$ with

$$
D\,I(F(0)) < I(F(t)) < \infty,\qquad
I(G)=\int_{\mathbb R^6}\frac{|\nabla G|^2}{G}\,dv.
$$

The viscosity and the cutoff radius both equal $\varepsilon$ for the entire trajectory. The initial factor $Q$ has zero mean and $\int |v|^2 Q(v)\,dv=3$. It lies between two positive multiples of the standard Maxwellian. It has finite weighted Fisher information and the required high moments for every exponent in the paper. Taking $D=1$, [Appendix.hard_cutoff_counterexample](KacLandau/HardCounterexample.lean) compares ordinary integrals and gives the pointwise equation in divergence form. The theorem `Appendix.not_hard_cutoff_antitone` refutes the proposed universal bound over $[-3,1]$.

The datum in this amplification theorem may depend on $D$ and $\varepsilon$. The [fixed-input construction](#one-fixed-input-for-the-printed-family) below treats the exact printed approximation. The paper invokes a uniform Fisher bound at the regularized stage and states monotonicity for the limiting weak solution. The latter result stands.

#### Proof of the counterexample

1. **Keep the original operator.** [The profile check](KacLandau/HardCounterexample.lean) includes bounded derivatives of all orders. [Differentiation of the flux](KacLandau/HardFlux.lean) kills the radial derivative term by $a(z)z=0$. The [ordered pair divergence](KacLandau/HardDivergence.lean) gives the Cartesian operator with the paper's factor $1/(2N)$, including on the collision diagonals. Put $v=\varepsilon x$ and $t=\varepsilon^3\tau$. By [exact scaling](KacLandau/HardScale.lean), the law $G$ of $x$ has generator $L_0+\varepsilon^2\Delta$, where $L_0$ is the collision term with cutoff radius one. Both Fisher values acquire the same factor $\varepsilon^2$.

2. **Test a single angular mode.** Write $z=x_1-x_2$, $r=|z|$, $s=r^2$, $E=|x_1|^2+|x_2|^2$, and $A=z_1^2-z_2^2$ in Cartesian coordinates. For a smooth compact energy cutoff $\kappa$ and a smooth scalar $B$, write $\Phi_B=\kappa(E) B(s) A$. Direct [angular differentiation](KacLandau/HardAngularMotion.lean) gives
   $$L_0\Phi_B=-12\,\chi(r)r^{-3}\Phi_B$$
   with value zero on the diagonal. Every such test supported in $s\le1$ is annihilated by $L_0$. A test supported in $s\ge1+\eta$ with $\eta>0$ has a [smooth compact preimage](KacLandau/HardAngular.lean) under $L_0$ by division by the eigenvalue away from the inactive region.

3. **Prepare a nonzero inner pairing.** Use the two [ramps](KacLandau/HardRamp.lean)
   $$B_-(s)=\chi((s-1)/h+3),\qquad B_+(s)=\chi((s-1)/h).$$
   Let $\phi_\pm=\Phi_{2s B_\pm'}$. Start in cutoff units with a normalized square of the sum of three [smooth bumps](KacLandau/HardInitialData.lean) of outer radius $1/8$ centered at $0$ and $\pm e_1$. The product density times $A$ is nonnegative near $s=1$ and strictly positive near $(e_1,0)$. Choose $\kappa$ equal to one near $E=1$. [Integration along dilations](KacLandau/HardInitialRay.lean) and [a change of variables](KacLandau/HardInitialDilation.lean) give a [lower bound](KacLandau/HardInitial.lean) $c>0$ for the pairing with $\phi_-$ for all sufficiently small $h$. The inner ramp gains exactly one along every ray in a fixed neighborhood. The [mixture estimates](KacLandau/HardScaleGaussian.lean) give common bounds $M$ for the rescaled densities and $C$ for the rescaled initial information, independent of the two corrections below.

4. **Turn a discrepancy into large Fisher information.** Use the compact field $V=a\kappa(E)A x$ and the multiplier $b=B_--B_+$. The [variational test](KacLandau/HardStripField.lean) has integrand
   $$2\operatorname{div}(bV)-|bV|^2=2a(\phi_--\phi_+)+2b\operatorname{div} V-b^2|V|^2.$$
   For fixed $a$, the last two terms go to zero in $L^1(dx)$ because $|b|\le1$ and $s=1$ has zero volume. The [estimate](KacLandau/HardStripLimit.lean) is therefore uniform against all densities bounded by $M$. First choose $a$ large, then $h$ small. A discrepancy of at least $c/4$ now forces $I(G)>DC$.

5. **Impose the exact normalization.** Denote the three-bump law by $P$ and its dilation by a factor $L$ by $P_L$. In cutoff units take $(1-\delta)P+\delta P_L$. For sufficiently small $\varepsilon$ one can [choose $L\ge1$](KacLandau/HardNormal.lean) so that after dilation by $\varepsilon$ the energy is exactly three. In physical variables mix the resulting density with the standard Maxwellian, again with weight $\delta$. Evenness preserves zero mean. Take the tensor square only after both mixtures. It retains [at least $(1-\delta)^4$](KacLandau/HardPerturb.lean) of the original product density in cutoff units. With $h$ fixed, a small enough $\delta$ keeps the inner pairing above $3c/4$, uniformly in both scales. This gives the [normalized positive data](KacLandau/HardBalanced.lean).

6. **Find the discrepancy at a finite time.** Take $\psi$ with $L_0\psi=\phi_+$. Choose $T$ so large that $2\|\psi\|_\infty<Tc/8$. The integrated equation for $\psi$ gives a time $0<\tau\le T$ with generator pairing below $c/8$. For all sufficiently small positive $\varepsilon$, the heat error $\varepsilon^2\|\Delta\psi\|_\infty$ is below $c/8$. The inner pairing changes by at most $\varepsilon^2 T\|\Delta\phi_-\|_\infty<c/4$. At this same time the inner pairing exceeds $c/2$ and the outer pairing is below $c/4$. These [time estimates](KacLandau/HardPairings.lean) require no limiting law. The [maximum principle and rescaling](KacLandau/HardAmplification.lean) apply the previous step and return to physical time. Finally [the entropy balance and continuity of one strict variational test](KacLandau/HardAngularThermal.lean) give an earlier positive time with the same strict increase and finite information.

### One fixed input for the printed family

Let $N=2$ and take the regularization displayed in Appendix A of [arXiv v2](https://arxiv.org/html/2506.14309v2#A1). Write $E(x)=|x_1|^2+|x_2|^2$ and use the full six-dimensional gradient. The Lean objects [initial and Family](KacLandau/PrintedFamily.lean) prescribe

$$
\begin{aligned}
g_\varepsilon(v)&=(f_0*\eta_\varepsilon)(v),\qquad
\eta_\varepsilon(v)=\varepsilon^{-3}\eta(v/\varepsilon),\\
f_{0,\varepsilon}(v)&=(g_\varepsilon(v)+\varepsilon)
  \big[1-\chi(\varepsilon |v|)+\chi(\varepsilon |v|)e^{-|v|^2}\big],\\
F_\varepsilon(0)&= f_{0,\varepsilon}^{\otimes 2},\qquad
I(F)=\int_{\mathbb R^6}\frac{|\nabla F|^2}{F}.
\end{aligned}
$$

The same $f_0,\chi,\eta$ occur at every $\varepsilon>0$. The operator multiplies the Landau matrix by $\chi(|v-w|/\varepsilon)$ and adds $\varepsilon\Delta$. [Family.equation](KacLandau/PrintedCounterexample.lean) verifies the [divergence form](KacLandau/PrintedDivergence.lean), including the diagonal, and uniqueness among bounded classical solutions on each finite time interval.

Two statements require separate arguments.

* **Uniform bound.** For every input probability density, every admissible cutoff and mollifier, every $-3\le\gamma\le1$ and every $T>0$, [no_uniform_bound](KacLandau/PrintedCounterexample.lean) constructs the family and proves
  $$
  \inf_{0\le t\le T} I(F_\varepsilon(t))\longrightarrow+\infty
  \qquad(\varepsilon\downarrow0).
  $$
  This concerns the displayed mass. Dividing by that mass changes the bound.
* **Time monotonicity.** Take $\gamma=-3$. [fixed_input_counterexample](KacLandau/PrintedCounterexample.lean) gives a radial smooth nonnegative unit-mass mollifier supported inside the unit ball. For every $\delta>0$ one can choose a smooth compactly supported probability density $f_0$ and an admissible cutoff $\chi$ such that, for some $0<\varepsilon_*<\delta$ and $0<t<\varepsilon_*$,
  $$
  I(F_{\varepsilon_*}(0))<I(F_{\varepsilon_*}(t))<\infty.
  $$
  The density $f_0$ has zero mean, energy three, [finite weighted Fisher information and all polynomial moments](KacLandau/PrintedAdmissible.lean). The comparison uses [finite ordinary integrals](KacLandau/PrintedWitness.lean) of the same positive solution. Its mass is constant in time, so strict growth also holds for the normalized joint probability law. The input and cutoff may depend on $\delta$. The proof gives one violating member of a fixed family. It leaves open whether a single choice has violations at infinitely many viscosities tending to zero.

#### Why the information diverges

Write $Z_\varepsilon=\int f_{0,\varepsilon}$. The printed background gives $Z_\varepsilon\ge |B_1|\varepsilon^{-2}$. For a compactly supported field $V$, integration by parts gives

$$
I(F)\ge \int F(2\operatorname{div}V-|V|^2).
$$

Use [the field](KacLandau/PrintedLowerField.lean) $V(x)=\varepsilon^2 x\,\beta(\varepsilon^2 E(x))$, with $\beta=1$ on $[0,10]$ and zero above $11$. Its payoff is $\varepsilon^2 W(\varepsilon^2 E)$ with $W\ge4$ on $[0,8]$. Outside this last region some particle has $|v|>2/\varepsilon$, where the Gaussian factor applies. The [tail estimate](KacLandau/PrintedLowerTest.lean) gives initial payoff at least $\varepsilon^2 Z_\varepsilon^2$ for small $\varepsilon$. The collision term kills every function of $E$. The heat term changes the pairing by at most $C T\varepsilon^5 Z_\varepsilon^2$ on $[0,T]$. Thus [the propagated estimate](KacLandau/PrintedVirial.lean) gives the lower bound $|B_1|^2/(2\varepsilon^2)$ for all sufficiently small $\varepsilon$.

#### How strict growth survives the background

The approximation affects pairs in which one particle lies in a narrow packet and its partner lies in the extended background. Their initial information can be large. A local angular test alone would miss this contribution. The proof retains it with a second field supported away from the angular test.

1. **Choose the family.** Pick a small auxiliary $\rho>0$ and put $b=\rho^{12}$, $\varepsilon_*=b^6$. Let $S$ be the smooth transition from zero to one on $[0,1]$ and $R=1-(1-S)^2$. The [profile](KacLandau/PrintedJumpProfile.lean)
   $$
   \chi(r)= b R(8(r-1)/b^2)+(1-b)R(2r-3)
   $$
   vanishes through $1$, equals $b$ from $1+b^2/8$ to $3/2$, and equals one from $2$ on. Each derivative has a [finite bound](KacLandau/PrintedJumpBounds.lean). In units of $\varepsilon_*$ use a [symmetric seed](KacLandau/PrintedCoreSeed.lean) of three packets centered at $0,\pm e_1$. Mix in a dilated copy with weight $\varepsilon_*^8$, choosing its dilation so that the [physical density](KacLandau/PrintedCorePhysical.lean) has energy three. This defines $f_0$. Keep this choice and the profile fixed when forming every $f_{0,\varepsilon}$.

2. **Rescale the chosen member.** In the rest of the argument write $\varepsilon=\varepsilon_*$. With $G(\tau,x)=\varepsilon^6 F_\varepsilon(\varepsilon^3\tau,\varepsilon x)$ the viscosity becomes $\varepsilon^2$. The scaled initial factor is exactly
   $$
   (p(x)+q(x)+\varepsilon^4)
   [1-\chi(\varepsilon^2 |x|)+\chi(\varepsilon^2 |x|)e^{-\varepsilon^2 |x|^2}],
   $$
   where $p$ and $q$ are the [convolutions of the two components](KacLandau/PrintedCore.lean), including their mixture weights. The [transfer identity](KacLandau/PrintedTransfer.lean) is $I(G(\tau))=\varepsilon^2 I(F_\varepsilon(\varepsilon^3\tau))$.

3. **Separate the two angular pairings.** Use the degree-two mode from the preceding proof with inner and outer ramps in $s=|x_1-x_2|^2$ of width $b^2$. The [initial inner pairing](KacLandau/PrintedCoreTrace.lean) is bounded below by a positive constant. The collision generator kills the inner test. On the outer ramp it maps a [suitable primitive](KacLandau/PrintedJumpOperator.lean) to $b$ times the outer test. The heat error in the inner pairing over $[0,C/b]$ is $O(b^7)$. Integrating the primitive equation yields a [time of separation](KacLandau/PrintedJumpTime.lean) in that interval. The discrepancy gives a compact field with [Fisher payoff](KacLandau/PrintedJump.lean) at least $H/b^2$ for some $H>0$.

4. **Retain the other pairs.** For particle $i$ use the field $-\nabla p(x_i)/(p(x_i)+\varepsilon^4)$ times a [smooth mask](KacLandau/PrintedBase.lean) on the other particle $j$. The mask vanishes for $|x_j|\le K$ and $\varepsilon^2|x_j|\ge3$, and equals one for $|x_j|\ge K+1$ and $\varepsilon^2|x_j|\le2$. Choose $K$ large enough that this field vanishes on the support of the angular field. Completing the square and using the [relative score bound](KacLandau/PrintedTail.lean) gives an [initial deficit](KacLandau/PrintedGap.lean) at most $M/\rho^8$.

5. **Control the change in this second payoff.** The [derivative bounds](KacLandau/PrintedJet.lean) through order three of the approximate score control two derivatives of its scalar payoff. On its support the Coulomb coefficients give a [generator estimate](KacLandau/PrintedLossPoint.lean) of order $\rho^{-8}(\varepsilon^2+|x_j|^{-1})$. The solution is bounded by a [Gaussian plus a constant of order $\varepsilon^4$](KacLandau/PrintedLossBarrier.lean). The spatial integral of the generator bound over the support costs $O(\varepsilon^{-4}\rho^{-8})$, so the constant part contributes only $O(\rho^{-8})$. The [weak equation](KacLandau/PrintedBaseline.lean) bounds the loss up to time $C/b$ by $LC/(b\rho^8)$.

6. **Compare at the same time.** Disjoint support makes the quadratic penalties additive. The [net gain](KacLandau/PrintedIncrease.lean) is strictly positive for small $\rho$ since
   $$
   \frac{M}{\rho^8}+\frac{LC}{b\rho^8}<\frac{H}{b^2},
   \qquad b=\rho^{12}.
   $$
   [Physical time](KacLandau/PrintedPhysical.lean) is then less than $\varepsilon_*$. Positivity follows from Gaussian comparison. Entropy dissipation and continuity of the strict test give an [earlier time with finite information](KacLandau/PrintedTransferFinite.lean).
