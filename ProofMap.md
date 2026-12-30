# From two equations to four limits

This guide traces the Lean proofs of [Feng and Wang’s main results](https://arxiv.org/html/2506.14309v2#S1.SS3). All declaration names below are relative to the `KacLandau` namespace. See the [README](README.md) for the assumptions, examples and build instructions.

The [guide to the original proof](OriginalProof.md) covers the finite and limiting hierarchies, the stochastic model and Appendix A. This page follows the independent proof of the main convergence theorems.

## Where to start

The public entry points [`paper` and `Article.bounded_tests`](KacLandau/Article.lean) bring together five steps.

1. [`SmoothSolution.reference`](KacLandau/StrongTrace.lean) derives the time regularity needed for the argument from the positive-time Schwartz solution and its weak initial trace.
2. [`CbFamily.master`](KacLandau/BoundedTests.lean) and [`integrated_family_iff`](KacLandau/IntegratedSystem.lean) reduce the two formulations of the particle equation to the same problem with compactly supported tests.
3. [`MasterFamily.selected`](KacLandau/MasterExistence.lean) uses uniqueness to identify the given solution with the limit of the collision approximations. The rest of the argument uses properties of the constructed limit.
4. [`Reference.pair_estimate`](KacLandau/PairEstimate.lean) establishes a marginal identity, a property of the zero set and a space-time square-integrability estimate for the two-particle collision quotient. The structure `PairEstimate` collects these facts.
5. [`uniform_of_selected`](KacLandau/UniformResults.lean) first proves contiguity of the joint particle laws with respect to the product laws along any sequence of times $t_N\in[0,T]$. It then deduces the four limits. Use `UniformChaos.at_time` to specialize to a fixed time.

For the fixed-time argument, [Main.lean](KacLandau/Main.lean) also provides `contiguous_and_chaotic`. Its inputs include `Reference`, which already incorporates the strong initial trace, and `MasterFamily`.

## Equations and normalization

In three-dimensional Euclidean space, [Kernel.lean](KacLandau/Kernel.lean) defines

$$
a(z)=|z|^\gamma(|z|^2 I-z\otimes z),\qquad b(z)=-2|z|^\gamma z.
$$

Both kernels vanish at the origin. The nonlinear operator [`landau`](KacLandau/Landau.lean) is

$$
\nabla\cdot((a*f)\nabla f-(b*f)f).
$$

For a configuration $x=(v_1,\dots,v_N)$, write $D_{ij}=\nabla_i-\nabla_j$. The generator [`landauMaster`](KacLandau/Master.lean) acts on test functions by summing over ordered pairs of particles,

$$
L_N\varphi=\frac1{2N}\sum_{i,j}
   \left(a(v_i-v_j):D_{ij}^2\varphi+
         2b(v_i-v_j)\cdot D_{ij}\varphi\right).
$$

The factor of two in [`pairOp`](KacLandau/Coordinates.lean) gives the drift coefficient $1/N$ in the weak formulation of the paper. The diagonal terms vanish.

[`master_eq`](KacLandau/Master.lean) expresses the generator as a sum of second angular derivatives along planar rotations of the relative velocity. The implementation sums over ordered pairs of coordinate axes as well as ordered pairs of particles. A collision fixes the center-of-mass velocity and rotates the relative velocity. The particle increments are opposite, each with magnitude equal to half that of the relative-velocity increment. This factor enters both the first- and second-order terms in [`jet`](KacLandau/Coordinates.lean).

For positive viscosity, [Hard.divergence_eq](KacLandau/HardDivergence.lean) verifies on $C^2$ functions the identity

$$
L_{N,\varepsilon}\varphi
=\frac{1}{2N}\sum_{i,j}D_{ij}\cdot
\bigl(\chi(|v_i-v_j|/\varepsilon)a(v_i-v_j)D_{ij}\varphi\bigr)
+\varepsilon\sum_i\Delta_i\varphi.
$$

The [radial derivative cancels](KacLandau/HardFlux.lean) by transversality. [Appendix.hard_cutoff_counterexample](KacLandau/HardCounterexample.lean) proves strict growth of joint Fisher information for this operator at $N=2$, $\gamma=-3$. The [proof guide](OriginalProof.md#fixed-positive-viscosity) gives the order of the choices of layer thickness, observation time, viscosity and initial data.

For the specific family printed in Appendix A, [Printed.Family](KacLandau/PrintedFamily.lean) fixes the input, mollifier and cutoff across all viscosities. [Printed.Family.equation](KacLandau/PrintedCounterexample.lean) gives the divergence equation and classical uniqueness. The two Fisher estimates use different tests.

| Claim at $N=2$ | Lean argument |
| --- | --- |
| The unnormalized information diverges uniformly on $[0,T]$ for every fixed input and all $\gamma\in[-3,1]$. | [Printed.uniform_divergence](KacLandau/PrintedVirial.lean) propagates an energy-dependent test using only the viscosity and conserved mass. |
| At $\gamma=-3$ one fixed family contains a member with strict growth at finite information. | [Printed.scaled_increase](KacLandau/PrintedIncrease.lean) combines the [angular gain](KacLandau/PrintedJump.lean) with the [initial score estimate](KacLandau/PrintedGap.lean) and [loss bound](KacLandau/PrintedBaseline.lean). [Printed.witness](KacLandau/PrintedWitness.lean) transfers it to physical variables. |

[Printed.fixed_input_counterexample](KacLandau/PrintedCounterexample.lean) gives both conclusions for the same family. [Printed.Rises.integrals](KacLandau/PrintedWitness.lean) also proves failure of time monotonicity after normalization by the conserved mass. See the [proof and quantifiers](OriginalProof.md#one-fixed-input-for-the-printed-family).

## Construction of particle solutions and the role of uniqueness

[Rotation.lean](KacLandau/Rotation.lean) and [Collision.lean](KacLandau/Collision.lean) show that the collision maps are invertible and preserve Lebesgue measure and total energy. For $r_m=1/(m+1)$, rotations by $\pm r_m$ give a centered second difference. The collision frequency is truncated at $\min(m+1,|v_i-v_j|^\gamma)$. [Schedule.lean](KacLandau/Schedule.lean) chooses the time step so that each step is a positive averaging operator preserving constants. [Reversible.lean](KacLandau/Reversible.lean) establishes duality between the backward evolution of tests and the forward evolution of densities.

Passing to the limit requires a common integrable majorant for the difference quotients. In [AngularDomain.lean](KacLandau/AngularDomain.lean), `OrbitBound` retains the factor $|z|$ in the angular acceleration term and $|z|^2$ in the second-order term. At $\gamma=-3$ the worst local singularity is $|z|^{-2}$, which is integrable on a three-dimensional ball. [AngularFormula.lean](KacLandau/AngularFormula.lean) verifies the bound for compactly supported tests and [ProductBounds.lean](KacLandau/ProductBounds.lean) for products of Schwartz densities. In [Consistency.lean](KacLandau/Consistency.lean), `Domain.valid` gives a one-step error estimate uniform over all $[0,1]$-valued tests.

For fixed $N$, the density bound $M^N$ and unit mass give an $L^2$ bound. [WeakLimit.lean](KacLandau/WeakLimit.lean) constructs the weak limits using a common ultrafilter and the Riesz representation theorem in Hilbert space. [Exhaust.lean](KacLandau/Exhaust.lean) uses cutoffs on energy sublevel sets to prevent loss of mass at infinity. [Forward.lean](KacLandau/Forward.lean), [WeakEquation.lean](KacLandau/WeakEquation.lean) and [SystemLimit.lean](KacLandau/SystemLimit.lean) establish the weak equation, exchangeability, conservation of energy and the duality identity.

Two further arguments relate the test classes.

* [IntegratedWeak.lean](KacLandau/IntegratedWeak.lean) recovers the time derivative for compactly supported $C^2$ tests from the integral identity and weak continuity of bounded densities. [TimeCap.lean](KacLandau/TimeCap.lean) extends the essential bound to every observation time for the weakly continuous representative.
* [ShellCut.lean](KacLandau/ShellCut.lean) proves $L_N(\chi\varphi)=\chi L_N\varphi$ for smooth cutoffs $\chi$ in the total energy. Suppose $F$ solves the weak equation in the main text and $G$ solves the equation for compactly supported tests with the same initial data. Their integrals against $\chi$ agree. [Blend.lean](KacLandau/Blend.lean) uses this equality to show that $\chi G+(1-\chi)F$ is a probability density. [BoundedTests.lean](KacLandau/BoundedTests.lean) proves that it solves the weak equation of the main text. Uniqueness identifies this density with $F$. Expanding the cutoff then gives equality on the full configuration space.

For every interaction exponent in the paper, [IntegratedWeak.unique_master](KacLandau/AppendixNextUnique.lean) now proves uniqueness. The proof localizes the difference of two solutions, mollifies in velocity and removes the collision cutoffs. [Article.sde_family](KacLandau/ParticleRealization.lean) applies this result to the one-time laws of the antisymmetric SDE.

Independently one can use the limit of the approximations. This is how [`exists_selected`](KacLandau/MasterExistence.lean) and `Article.exists_family` construct a family of solutions.

## From the weak initial trace to second-order dissipation

[Schwartz.lean](KacLandau/Schwartz.lean) uses continuous linear maps and Schwartz seminorms to control spatial derivatives, mixed derivatives and rapid decay on compact subintervals of positive time. The seminorms need no bound at time zero.

**Moments and the initial trace.** Set $s=\max(6,2\gamma+8)$. [MomentCut.lean](KacLandau/MomentCut.lean) and [CollisionMoment.lean](KacLandau/CollisionMoment.lean) construct truncated tests with quadratic growth in velocity and symmetrize over a pair of velocities. [MomentODE.lean](KacLandau/MomentODE.lean) and [WeakTrace.lean](KacLandau/WeakTrace.lean) first estimate the moment between two positive times. The energy identity and weak initial trace then allow the earlier time to tend to zero. This gives a bound on the moment of order $s$ on every finite time interval.

[TraceEnergy.lean](KacLandau/TraceEnergy.lean) derives a differential inequality for $R(t)=\int f_t^2$ that includes a weighted gradient term. [TraceCalculus.lean](KacLandau/TraceCalculus.lean) selects times tending to zero along which the product of time and dissipation becomes arbitrarily small. Testing at these times against a weighted version of $f_t$ yields the weighted squared-distance estimate in [TraceDistance.lean](KacLandau/TraceDistance.lean). The uniform density bound and the energy tail estimate then give strong convergence $f_t\to f_0$ in $L^1$ in [StrongTrace.lean](KacLandau/StrongTrace.lean).

**Coefficients and weights.** [SmoothKernel.lean](KacLandau/SmoothKernel.lean) and [KernelLimit.lean](KacLandau/KernelLimit.lean) first integrate by parts with the regularized factor $(|z|^2+\varepsilon)^{\gamma/2}$ and then pass to the singular kernel. The divergence $\bar c=\operatorname{div}(b*f)$ is defined by differentiating the convolution. [Charge.lean](KacLandau/Charge.lean) bounds the regularized divergence, which avoids treating the mass concentrated at the origin as an ordinary function at the Coulomb endpoint. [Elliptic.lean](KacLandau/Elliptic.lean) derives $\bar a(v)\geq c\langle v\rangle^\gamma I$ from the mass, energy and density bound. [Coefficients.lean](KacLandau/Coefficients.lean) collects the coefficient estimates.

With $d=\max(0,\gamma+2)$ and $\theta=2d-\gamma$, [Orders.lean](KacLandau/Orders.lean), [Window.lean](KacLandau/Window.lean) and [Weights.lean](KacLandau/Weights.lean) introduce the weights

$$
W=\frac{\langle v\rangle^\theta}{1+\delta\langle v\rangle^8},
\quad U=W\langle v\rangle^\gamma,\quad Z=W\langle v\rangle^d .
$$

The comparisons $W\leq\langle v\rangle^{\max(-\gamma,2\gamma+6)}$ and $Z^2\leq U\langle v\rangle^s$ explain where the two weights on the initial data enter the proof.

**Fisher information dissipation.** Write $g=f+\varepsilon$, $p=\nabla f/g$ and $H=\nabla p$. [FisherCalc.lean](KacLandau/FisherCalc.lean) and [FisherIdentity.lean](KacLandau/FisherIdentity.lean) differentiate the regularized functional. [Divergence.lean](KacLandau/Divergence.lean), [Absorb.lean](KacLandau/Absorb.lean) and [Production.lean](KacLandau/Production.lean) bound the remainders. The theorem [`uniform_fisher`](KacLandau/Uniform.lean) gives constants $D>0$ and $C>0$, independent of both regularization parameters, such that

$$
\frac{d}{dt}\underbrace{\int Wg|p|^2}_{I(t)}
 +D\underbrace{\int\left(Ug|H|^2+Ug|p|^4+Zg|p|^2\right)}_{J(t)}\le C.
$$

The weak initial trace alone leaves open the behavior of $I(t)$ at time zero. The convexity estimate in [Tangent.lean](KacLandau/Tangent.lean) and the initial squared-distance bound in [Horizon.lean](KacLandau/Horizon.lean) give

$$
 I(t)\ge I_0\quad\Longrightarrow\quad (I(t)-I_0)^2\le A t J(t),
$$

where $I_0$ is the initial weighted Fisher information and $A$ may depend on the regularization parameters. If $I(t)-I_0-Ct$ were positive at some time, it would be positive at all earlier times. The derivative of its reciprocal would then be at least $D/(At)$. Integrating back toward $t=0$ gives a contradiction. This is the argument of [`riccati_trace`](KacLandau/Riccati.lean). [Integrate.lean](KacLandau/Integrate.lean) deduces $\int_0^T J(t)\,dt\le (I_0+CT)/D$ and [FullWeight.lean](KacLandau/FullWeight.lean) removes the cutoff in the weight.

[Initial.lean](KacLandau/Initial.lean), [RootFisher.lean](KacLandau/RootFisher.lean) and [ClassicalFisher.lean](KacLandau/ClassicalFisher.lean) connect three formulations of the initial Fisher information. For the square-root formulation, [WeakPair.lean](KacLandau/WeakPair.lean) differentiates a pairing of two $L^2$ functions under translation. Density of smooth compactly supported functions in $L^2$ justifies weak integration by parts. [WeakSquare.lean](KacLandau/WeakSquare.lean) then gives the distributional derivative of the square. If $q=\nabla\sqrt{f_0}$, one may take $p_0=2q/\sqrt{f_0}$ on the positive set and zero on the zero set.

## The two-particle defect and the Coulomb singularity

Write $R(v,w)$ for [`raw`](KacLandau/PairOperator.lean), the single-pair operator applied to $f(v)f(w)$ without the prefactor $1/(2N)$. [MarginalIdentity.lean](KacLandau/MarginalIdentity.lean) uses the nonlinear equation to prove

$$
\int R(v,w)\,dw=\partial_t f(v).
$$

[ZeroSet.lean](KacLandau/ZeroSet.lean) uses the minimum principle in angular directions to show that $R(v,w)\ge0$ whenever $f(v)=0$. At a positive time the time derivative of a nonnegative solution vanishes at each zero. Combining these two facts with the marginal identity yields the almost-everywhere identity needed to recover the numerator from the quotient.

Set $Q=R/(f(v)f(w))$. The key estimate is

$$
  \int_0^T\iint f_t(v)f_t(w)|Q_t(v,w)|^2\,dv\,dw\,dt <\infty .
$$

At the Coulomb endpoint the squared drift can contribute a factor $|v-w|^{-4}$. [PairGap.lean](KacLandau/PairGap.lean) gains two powers of $|v-w|$ using the following identity, where $e=g|p|^2$ and subscripts denote evaluation at the indicated velocities.

$$
g_vg_w|p_v-p_w|^2
=|\nabla f_v-\nabla f_w|^2-(f_v-f_w)(e_v-e_w).
$$

By integration along a line segment in [Segments.lean](KacLandau/Segments.lean), each term is bounded in absolute value by a constant times $|v-w|^2$ times the segment average of the dissipation density. This leaves the locally integrable singularity $|v-w|^{-2}$ near the diagonal in three dimensions. [SegmentIntegral.lean](KacLandau/SegmentIntegral.lean) integrates the segment average by translation invariance. [CostBound.lean](KacLandau/CostBound.lean) combines the estimates near and away from the diagonal. [CostLimit.lean](KacLandau/CostLimit.lean) and [PairEstimate.lean](KacLandau/PairEstimate.lean) pass the uniform estimate on the nonnegative regularized integrals to the limiting quotient.

## From the tensorization defect to contiguity

This part draws on [§2 of Toan T. Nguyen’s *Tensorization Defect in Meanfield Regimes*](https://arxiv.org/html/2612.18937v1#S2). Contiguity here means that for every sequence of measurable $[0,1]$-valued tests, vanishing expectation under the reference product laws implies vanishing expectation under the joint particle laws. Each test may depend on all $N$ particles.

Under the one-particle law with density $f_t$, set

$$
 u(v)=\frac{\partial_t f(v)}{f(v)}, \qquad
 V(v,w)=\tfrac12\left(u(v)+u(w)-Q(v,w)\right).
$$

Here $V$ is the symmetrized kernel. Using the one-variable projection of $Q$, [Centering.lean](KacLandau/Centering.lean) shows that $u$ has mean zero, that $V$ is centered in each variable and that $B(t)=1+49\iint |Q|^2 f_tf_t$ is an integrable control function. [Defect.lean](KacLandau/Defect.lean) expresses the evolution error of the product density as

$$
(\partial_t-L_N) f_t^{\otimes N}=
 f_t^{\otimes N}\left(\frac1N\sum_{i\ne j}V(v_i,v_j)+\frac1N\sum_i u(v_i)\right).
$$

The second term accounts for the exclusion of the diagonal.

[DualBridge.lean](KacLandau/DualBridge.lean) and [Contiguity.lean](KacLandau/Contiguity.lean) pair this identity with backward tests. [Symmetrize.lean](KacLandau/Symmetrize.lean) introduces independent copies, and [Signs.lean](KacLandau/Signs.lean) controls the linear and quadratic terms in random signs. [PairAverage.lean](KacLandau/PairAverage.lean) treats pair averages of integrable kernels. [CubeTransfer.lean](KacLandau/CubeTransfer.lean) transfers the estimates back to the original probability space. For the scalar pairing $E_N$ and each positive integer $p$, the resulting inequalities hold at almost every time,

$$
 |E_N'|\le64B,\qquad
 |E_N'|\le16p\left(B(E_N+4^{-p})+r_N\right),
 \qquad r_N\to0 .
$$

[Propagation.lean](KacLandau/Propagation.lean) fixes $p$ and integrates the bound for $\log(E_N+4^{-p})$ on a short time interval. First $N\to\infty$, then $p\to\infty$. Subdividing the time interval propagates vanishing expectations from the terminal time back to the initial time. The terminal value is the expectation of the test under the product law. By duality its initial value is the desired expectation under the particle law.

[UniformDual.lean](KacLandau/UniformDual.lean) allows the terminal time to depend on $N$. The extended pairing can have a corner at $t_N$. This gives contiguity along any sequence $t_N\in[0,T]$.

## Duality in Section 2

### The signed terminal observable

For a continuous test $\varphi$ with $|\varphi|\le B$ and $B>0$, [Terminal.lean](KacLandau/Terminal.lean) defines

$$
U_N(x)=\binom{N}{k}^{-1}\sum_{\substack{S\subseteq [N]\\ |S|=k}}
                  \prod_{i\in S}\varphi(x_i).
$$

The sum counts each choice of $k$ labels exactly once. For $N\ge k$, exchangeability gives $\int U_N\,dF_N=\int\varphi^{\otimes k}\,dF_{N,k}$. The collision walk acts on $[0,1]$-valued tests, with terminal datum $w_N=(U_N+B^k)/(2B^k)$. Let $E_N(s)$ denote the pairing of the normalized backward observable at time $s$ with $f_s^{\otimes N}$. [Duality.identity](KacLandau/DualIdentity.lean) proves

$$
\left(\int \varphi\,df_T\right)^k-\int\varphi^{\otimes k}\,dF_{N,k}(T)
=2B^k\int_0^T E_N'(s)\,ds .
$$

The two terms on the left come from the endpoints $T$ and $0$, respectively. The proof establishes integrability of $E_N'$ down to zero before applying the fundamental theorem of calculus.

[BackwardLimit.lean](KacLandau/BackwardLimit.lean) proves Jensen's inequality for the discrete walk and constructs symmetric representatives by a weak $L^2$ limit. [VolumeLimit.lean](KacLandau/VolumeLimit.lean) uses a strictly positive Gaussian reference density to identify the limit against every Lebesgue-integrable test. This yields a single representative even where the Landau density vanishes. [BackwardEquation.lean](KacLandau/BackwardEquation.lean) proves the weak backward equation. The identity $\int L_N\psi=0$ for $\psi\in C_c^2$ permits the shift by a constant when undoing the normalization.

The theorem [Article.duality](KacLandau/Duality.lean) uses the same family $\Phi_N=2B^k W_N-B^k$ for the signed terminal data, the weak backward equation, the marginal identity at time zero and the two correlation limits. For each $\psi\in C_c^2$, its pairing is continuous up to $T$ and satisfies

$$
\frac{d}{dt}\int \psi\Phi_N(t)
=-\int (L_N\psi)\Phi_N(t),\qquad
\int\psi\Phi_N(T)=\int\psi U_N .
$$

### The ordered kernel and Proposition 2.2

Write $Q(v,w)$ for the symmetric two-particle quotient above, $u(v)=\partial_t f(v)/f(v)$ and $D(v,w)=a(v-w):\nabla^2 f(v)/f(v)$. [DirectedKernel.lean](KacLandau/DirectedKernel.lean) identifies the kernel of §2.1 on the set where both densities are positive as

$$
V_f(v,w)=u(v)-\tfrac12\big(Q(v,w)+D(v,w)-D(w,v)\big).
$$

Averaging over the two orders of $v,w$ gives the centered kernel used in the tensorization defect. The ordered sum retains the diagonal $V_f(v,v)=u(v)$. The theorem `directed_tensor_defect` proves the identity almost everywhere, including the treatment of zeros of the density. [DirectedCentering.lean](KacLandau/DirectedCentering.lean) proves cancellation in each variable separately.

The antisymmetric part drops out of the ordered sum but contributes to the square of the original kernel. [DirectedBound.lean](KacLandau/DirectedBound.lean) bounds the weighted squared Hessian quotient by the single-particle dissipation. [Directed.lean](KacLandau/Directed.lean) combines this estimate with the bound on $Q$ and a projection estimate for $u$. The conclusion includes both weighted space-time square integrals in Proposition 2.2 and time integrability of the spatial $L^2$ norm. The diagonal is estimated from its pointwise formula, independently of the product-measure equivalence class.

### Correlations, Lemma 2.4 and Proposition 2.3

[Cluster.lean](KacLandau/Cluster.lean) integrates out the complement of a set $S$ of labels under the reference product law to obtain $M_S$. Inclusion-exclusion defines $C_S$ from the $M_R$ with $R\subseteq S$. Inverting the sum recovers $M_S$. Averaging out any coordinate of $C_S$ indexed by $S$ gives zero. Hence distinct clusters are orthogonal. Parseval's identity and symmetry imply, for $j=|S|>0$ and any constant $c$,

$$
\binom Nj \int |C_S|^2\,df_t^{\otimes N}
\le \int |\Phi_N-c|^2\,df_t^{\otimes N}.
$$

The restriction to $j$ coordinates preserves the squared norm. For $j=2$, the elementary bound $N^2\le 4\binom N2$ for $N\ge 2$ accounts for the factor $N$ in the rescaled correlation.

[TerminalVariance.lean](KacLandau/TerminalVariance.lean) compares averaging over all subsets with averaging over disjoint blocks, using the symmetry of the multiplier. The mean square of the centered normalized terminal observable under the product law is at most $\lfloor N/k\rfloor^{-1/2}$. [DualChaos.lean](KacLandau/DualChaos.lean) applies the backward argument to the squared discrepancy. This gives a direct proof of Theorem 1.1 at the terminal time without using strong convergence of the marginals.

[BackwardVariance.lean](KacLandau/BackwardVariance.lean) freezes the scalar pairing before an arbitrary time $\tau_N\in[0,T]$. The same backward estimate thus controls the variance uniformly in the starting time. [Correlations.lean](KacLandau/Correlations.lean) restores the signed scale and proves uniform decay of the spatial squared norms of $C_{N,1}$ and $N C_{N,2}$ for this realization of the dual.

[CorrelationTests.lean](KacLandau/CorrelationTests.lean) gives the corresponding weak-star pairings. The test class in [WeakStar.lean](KacLandau/WeakStar.lean) requires an almost-everywhere spatial $L^2$ test, an integrable time profile of its norm and measurable scalar pairings for all sufficiently large $N$. The proof supplies their integrability in time and the vanishing of their time integrals. The construction does not require a jointly measurable choice of representatives.

[HierarchyAllLevels.lean](KacLandau/HierarchyAllLevels.lean) combines the same concentration estimate with the general level fluctuation bound. The resulting spatial estimate is uniform over all positive levels under the binomial scaling.

## Convergence and further checks

* [Strong.lean](KacLandau/Strong.lean) partitions the particles into disjoint blocks of size $k$. Under the product law the variance of the block average tends to zero. [UniformStrong.lean](KacLandau/UniformStrong.lean) uses contiguity and exchangeability, then takes as test the indicator of the set where one density dominates the other. This proves $L^1$ convergence of the marginals. Weak convergence against bounded tests follows directly.
* [Coupling.lean](KacLandau/Coupling.lean) places the common part of the two laws on the diagonal and couples the two remainders of equal mass. [UniformTransport.lean](KacLandau/UniformTransport.lean) uses equality of second moments and a uniform fourth-moment bound for the reference laws to control the cost. This gives $W_2$ convergence.
* [LogMoment.lean](KacLandau/LogMoment.lean) and [Entropy.lean](KacLandau/Entropy.lean) control the deviation of the average log density under the product law. [LogTail.lean](KacLandau/LogTail.lean) uses a density bound and a Gaussian reference function to control the truncation error. [UniformEntropy.lean](KacLandau/UniformEntropy.lean) transfers the truncated tests by contiguity. The resulting convergence of the mean absolute deviation under the particle law implies convergence of the entropy per particle.
* In [UniformResults.lean](KacLandau/UniformResults.lean), `uniform_of_along` turns convergence along arbitrary sequences of times into `TendstoUniformlyOn`.

[Gaussian.lean](KacLandau/Gaussian.lean) constructs the normalized Gaussian density in Mathlib’s Schwartz space. [Maxwell.lean](KacLandau/Maxwell.lean) verifies the nonlinear equation using the logarithmic gradient $-v$ and $a(z)z=0$. [Stationary.lean](KacLandau/Stationary.lean) uses rotational invariance to verify the particle equation with $C_b^2$ tests.

When $\gamma=0$, the linearity of the rotations makes the space spanned by monomials of fixed degree invariant under the generator. See [PolynomialOrbit.lean](KacLandau/PolynomialOrbit.lean), [ClosedMoments.lean](KacLandau/ClosedMoments.lean), [ShellApprox.lean](KacLandau/ShellApprox.lean) and [PolynomialUnique.lean](KacLandau/PolynomialUnique.lean), in that order. After an energy cutoff the finite-dimensional system of moment equations has a unique solution. The Stone–Weierstrass theorem on compact sets turns equality of moments into equality of measures. [Example.lean](KacLandau/Example.lean) applies the main result to these examples.
