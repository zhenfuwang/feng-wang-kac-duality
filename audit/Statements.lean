import KacLandau

/-! Check the primary theorem types in a fresh import. -/

open KacLandau Filter MeasureTheory Set
open scoped Topology ContDiff

#check KacLandau.paper
#check KacLandau.Article.bounded_tests
#check KacLandau.Article.sqrt_version
#check KacLandau.Article.coulomb
#check KacLandau.Article.classical_fisher
#check KacLandau.Article.entropy_integrable
#check KacLandau.Article.couplings
#check KacLandau.Article.uniform
#check KacLandau.Article.main_results
#check KacLandau.Article.theorem_1_1
#check KacLandau.Article.corollary_1_3
#check KacLandau.Article.theorem_1_4
#check KacLandau.Article.exists_family
#check KacLandau.Article.duality
#check KacLandau.Article.theorem_1_1_duality
#check KacLandau.Article.proposition_2_2
#check KacLandau.Article.proposition_2_3_weak_star
#check KacLandau.Article.proposition_2_3
#check KacLandau.Duality.identity
#check KacLandau.Cluster.lemma_2_4
#check KacLandau.main_results
#check KacLandau.contiguous_and_chaotic
#check KacLandau.theorem_1_1
#check KacLandau.corollary_1_3
#check KacLandau.theorem_1_4

#check KacLandau.MaxwellMolecules.well_posed
#check KacLandau.MaxwellMolecules.uniform
#check KacLandau.Equilibrium.solution
#check KacLandau.Equilibrium.example_all

#check KacLandau.Hierarchy.finite_hierarchy
#check KacLandau.Hierarchy.external_kernel
#check KacLandau.Hierarchy.distributional_limit
#check KacLandau.Hierarchy.lemma_4_4
#check KacLandau.Hierarchy.uniqueness_of_variational
#check KacLandau.Hierarchy.Compactness.lemma_2_5
#check KacLandau.Hierarchy.Compactness.full_sequence
#check KacLandau.Wiener.brownian
#check KacLandau.Wiener.channels
#check KacLandau.Article.all_positive_levels
#check KacLandau.SDE.iid_source
#check KacLandau.SDE.random_diagonal
#check KacLandau.Article.sde
#check KacLandau.SDE.single_particle_master
#check KacLandau.SDE.stationary_diagonal
#check KacLandau.Barrier.Approximation.converges
#check KacLandau.Barrier.proposition_A_1
#check KacLandau.Barrier.Entropy.production_eq_root
#check KacLandau.Barrier.Entropy.classical_entropy
#check KacLandau.Appendix.printed_mass_obstruction
#check KacLandau.Appendix.initial_regularization
#check KacLandau.Appendix.weak_from_classical
#check KacLandau.IntegratedWeak.momentum_energy_law

#check KacLandau.Hierarchy.Rows.split
#check KacLandau.Hierarchy.Rows.weightedEdge_ibp
#check KacLandau.Hierarchy.Rows.adjoint_terms
#check KacLandau.Hierarchy.Rows.endpoint_ramps
#check KacLandau.Hierarchy.Trace.Integrated.balance
#check KacLandau.Hierarchy.Bridge.endpoint
#check KacLandau.Hierarchy.regular_limit
#check KacLandau.Hierarchy.joint_sequence
#check KacLandau.Hierarchy.hierarchy_integrals
#check KacLandau.SDE.Approx.exists_martingale_law
#check KacLandau.SDE.Approx.PathSolution.uniform_fourth
#check KacLandau.SDE.Approx.exists_continuous_process
#check KacLandau.SDE.Approx.PathSolution.compensated_identity
#check KacLandau.Barrier.Entropy.gaussian_balance
#check KacLandau.Barrier.Entropy.cartesian_inequality
#check KacLandau.Appendix.prepared_data
#check KacLandau.Appendix.weak_entropy_from_classical
#check KacLandau.Appendix.uniform_entropy_bound

#check KacLandau.SDE.Approx.exists_martingale_process

#check KacLandau.Hierarchy.Bridge.local_endpoint
#check KacLandau.Barrier.Entropy.weak_scores
#check KacLandau.Appendix.weak_score_solution

#check KacLandau.Hierarchy.Bridge.spatial_identity
#check KacLandau.Hierarchy.Bridge.regular_limit
#check KacLandau.Hierarchy.Bridge.SlicesAt.products
#check KacLandau.Hierarchy.Bridge.projected_sequence
#check KacLandau.SDE.Approx.exists_isometric_process
#check KacLandau.SDE.Driver.exists_ordered_process
#check KacLandau.SDE.Driver.WienerIntegral.conditional_fourier
#check KacLandau.Appendix.projected_root_solution
#check KacLandau.Appendix.exists_entropy_le_initial
#check KacLandau.UniqueIntegrated.entropy_antitone
#check KacLandau.Appendix.correlated_projected_solution
#check KacLandau.UniqueIntegrated.projected_dissipation
#check KacLandau.IntegratedWeak.maxwellian_of_entropy

#check KacLandau.SmoothSolution.strictly_positive
#check KacLandau.Expansion.propagate
#check KacLandau.CbWeak.unique_master
#check KacLandau.Appendix.well_posed
#check KacLandau.Article.uniform_of_weak
#check KacLandau.Article.uniform_of_cb
#check KacLandau.Article.sde_exists
#check KacLandau.Article.sde_family
#check KacLandau.Hierarchy.Bridge.countable_products
#check KacLandau.Hierarchy.Bridge.independent_slice
#check KacLandau.Hierarchy.Bridge.frame_nonsingular
#check KacLandau.Hierarchy.Bridge.exhaustion
#check KacLandau.Hierarchy.Bridge.universal_projection
#check KacLandau.Hierarchy.Bridge.Exhaustive.integrated_error
#check KacLandau.Hierarchy.Bridge.Exhaustive.approximates
#check KacLandau.Hierarchy.Bridge.Exhaustive.mixed
#check KacLandau.Hierarchy.Bridge.projection_terms
#check KacLandau.Hierarchy.Bridge.projection_limit
#check KacLandau.Hierarchy.Bridge.liftedRate_eq
#check KacLandau.Hierarchy.Bridge.WeakStrip.tail
#check KacLandau.Hierarchy.Bridge.strip_uniqueness
#check KacLandau.Hierarchy.Bridge.strip_vanish
#check KacLandau.Hierarchy.Bridge.vanish_of_adjoint
#check KacLandau.Hierarchy.Bridge.energy_sequence
#check KacLandau.Hierarchy.Difference.integrate_lower
#check KacLandau.Hierarchy.Difference.dual_tail
#check KacLandau.SDE.Driver.Levy.Hyp.characteristic
#check KacLandau.SDE.Driver.ArrayLaw.of_cf
#check KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.law_eq
#check KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.future_path
#check KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.initial_indep
#check KacLandau.SDE.Driver.exists_mesh_process
#check KacLandau.SDE.Driver.exists_brownian_process
#check KacLandau.SDE.Driver.WienerIntegral.continuous_modification
#check KacLandau.SDE.Driver.WienerIntegral.characteristic
#check KacLandau.SDE.Driver.WienerIntegral.increments_law
#check KacLandau.SDE.Driver.WienerIntegral.brownian_channels
#check KacLandau.SDE.Driver.WienerIntegral.exists_joint_brownian
#check KacLandau.SDE.Driver.WienerIntegral.MeshSolution.antisymmetric_brownian
#check KacLandau.SDE.Driver.WienerIntegral.compact_limit
#check KacLandau.SDE.Driver.WienerIntegral.unrestricted_limit
#check KacLandau.SDE.Driver.WienerIntegral.particle_limit
#check KacLandau.SDE.Driver.WienerIntegral.ordered_limit
#check KacLandau.Barrier.Entropy.Root.Uniqueness.commutator
#check KacLandau.Barrier.Entropy.Root.Uniqueness.patch_energy
#check KacLandau.Barrier.Entropy.Root.Uniqueness.avg_cost
#check KacLandau.IntegratedWeak.same_density
#check KacLandau.IntegratedWeak.unique_master
#check KacLandau.IntegratedWeak.entropy_antitone
#check KacLandau.IntegratedWeak.interval_cost
#check KacLandau.IntegratedWeak.cost_bound
#check KacLandau.IntegratedWeak.entropy_with_dissipation
#check KacLandau.IntegratedWeak.projected_dissipation
#check KacLandau.IntegratedWeak.uniform_bounded_tests
#check KacLandau.Barrier.Approximation.full_limit
#check KacLandau.Appendix.InitialApproximation.full_limit

#check KacLandau.Barrier.Sizes.regularized_lOne
#check KacLandau.Barrier.Viscous.compact
#check KacLandau.Barrier.Viscous.exists_limit
#check KacLandau.Barrier.Viscous.converges
#check KacLandau.Barrier.continuum_converges
#check KacLandau.Barrier.continuum_limit
#check KacLandau.Appendix.regularized_law_of_size
#check KacLandau.Appendix.classical_continuum_limit
#check KacLandau.Appendix.product_continuum

#check KacLandau.Hierarchy.Bridge.same_meas
#check KacLandau.Hierarchy.Bridge.higher_meas
#check KacLandau.Hierarchy.Bridge.same_diff
#check KacLandau.Hierarchy.Bridge.higher_diff
#check KacLandau.Hierarchy.Bridge.Exhaustive.kernel_projection
#check KacLandau.Hierarchy.Bridge.Exhaustive.split_integral
#check KacLandau.Hierarchy.Bridge.Exhaustive.differential_limit
#check KacLandau.Hierarchy.Bridge.Exhaustive.tail_of_sign
#check KacLandau.Hierarchy.Bridge.vanish_of_sign
#check KacLandau.Hierarchy.Bridge.projected_energy_limit

#check KacLandau.Spatial.mixed_raw_marginal
#check KacLandau.PDF.jointFisher_eq_score
#check KacLandau.JointFisher.finite_iff
#check KacLandau.InitialScore.tensor_jointFisher
#check KacLandau.IntegratedWeak.jointFisher_antitone
#check KacLandau.IntegratedWeak.jointScore_bound
#check KacLandau.IntegratedWeak.tensor_jointScore
#check KacLandau.IntegratedWeak.shiftFisher_antitone
#check KacLandau.IntegratedWeak.common_score
#check KacLandau.JointFisher.Angular.ClassicalMaster.antitone
#check KacLandau.JointFisher.Angular.limit_le
#check KacLandau.Hierarchy.Bridge.Moll.comm_bound
#check KacLandau.Hierarchy.Bridge.Moll.Local.gradient_estimate
#check KacLandau.Hierarchy.Bridge.Moll.Local.weak_derivative
#check KacLandau.Hierarchy.Bridge.Moll.regularize_strong
#check KacLandau.Hierarchy.Bridge.Moll.Local.strong_gradient
#check KacLandau.Hierarchy.Bridge.Moll.Local.renormalized
#check KacLandau.Hierarchy.Bridge.Moll.Local.identity
#check KacLandau.Hierarchy.Bridge.Moll.Local.renormalized_inequality
#check KacLandau.Hierarchy.Bridge.Moll.Local.landau_inequality
#check KacLandau.Hierarchy.Bridge.Moll.Equation.localize
#check KacLandau.Hierarchy.Bridge.Moll.Equation.landau
#check KacLandau.Hierarchy.Bridge.Moll.LocalField.of_restrict
#check KacLandau.Hierarchy.Exchange.charge_schur
#check KacLandau.Hierarchy.Exchange.divergence_bound
#check KacLandau.Hierarchy.Exchange.divergence_weak
#check KacLandau.Hierarchy.Exchange.bilinear_test
#check KacLandau.Hierarchy.Exchange.adjoint
#check KacLandau.Hierarchy.Exchange.rates
#check KacLandau.Hierarchy.Exchange.source_lower
#check KacLandau.Hierarchy.Exchange.drag_integrable
#check KacLandau.Hierarchy.Exchange.boundary_small
#check KacLandau.Hierarchy.Exchange.tensor_transport
#check KacLandau.Hierarchy.Exchange.tensor_transport_int
#check KacLandau.Hierarchy.Exchange.Patch.truncated
#check KacLandau.Hierarchy.Exchange.Distribution.tail
#check KacLandau.Hierarchy.Exchange.LinearSystem.unique
#check KacLandau.Hierarchy.Exchange.LinearSystem.differential
#check KacLandau.Hierarchy.Exchange.nonnegative
#check KacLandau.Appendix.classical_invariant
#check KacLandau.Appendix.classical_small
#check KacLandau.Appendix.classical_one
#check KacLandau.Appendix.viscous_family
#check KacLandau.Appendix.product_viscous_family
#check KacLandau.Appendix.strong_viscous
#check KacLandau.Appendix.strong_gaussian
#check KacLandau.Appendix.strong_master
#check KacLandau.Appendix.strong_viscosity_limit
#check KacLandau.Appendix.strong_product_viscosity
#check KacLandau.Appendix.cutoff_slope_impossible
#check KacLandau.Appendix.profile_slope_impossible
#check KacLandau.Appendix.soft_smooth
#check KacLandau.Appendix.soft_slope_formula
#check KacLandau.Appendix.soft_slope
#check KacLandau.Appendix.soft_limit
#check KacLandau.Hierarchy.Exchange.LinearSystem.all_levels
#check KacLandau.Hierarchy.Exchange.place_mp
#check KacLandau.Hierarchy.PhysicalBound.joint_convolution
#check KacLandau.Hierarchy.Exchange.physical_extension
#check KacLandau.Hierarchy.Exchange.density_probe
#check KacLandau.Hierarchy.Exchange.Physical.source_norm
#check KacLandau.Hierarchy.Exchange.Physical.source_linear
#check KacLandau.Hierarchy.Exchange.Physical.localize_weight
#check KacLandau.Hierarchy.Exchange.Physical.charge_tendsto_spatial
#check KacLandau.Hierarchy.Exchange.Physical.realize
#check KacLandau.Hierarchy.Exchange.Physical.represent
#check KacLandau.Hierarchy.Exchange.Physical.forcing_lp
#check KacLandau.Hierarchy.Exchange.Physical.Weak.localize
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.weak
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.system
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.positive_levels
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.unique
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.differential
#check KacLandau.Hierarchy.Exchange.Physical.Distributional.nonnegative

#check KacLandau.Hierarchy.Exchange.Physical.Direct.cancel
#check KacLandau.Hierarchy.Exchange.Physical.Direct.young
#check KacLandau.Hierarchy.Exchange.Physical.Direct.section_sign
#check KacLandau.Hierarchy.Exchange.Physical.Direct.slot_sign
#check KacLandau.Hierarchy.Exchange.Physical.Direct.smooth_sign
#check KacLandau.Hierarchy.Exchange.Physical.Direct.thermal_limit
#check KacLandau.Hierarchy.Exchange.Physical.Direct.weak_sign
#check KacLandau.Hierarchy.Exchange.Physical.Direct.balance
#check KacLandau.Hierarchy.Exchange.Physical.Direct.heat_bound
#check KacLandau.Hierarchy.Exchange.Physical.Direct.source_limit
#check KacLandau.Hierarchy.Exchange.Physical.Direct.adjusted_limit
#check KacLandau.Hierarchy.Exchange.Physical.Direct.tail
#check KacLandau.Hierarchy.Exchange.Physical.Direct.differential
#check KacLandau.Hierarchy.Exchange.Physical.Direct.projected
#check KacLandau.Hierarchy.Exchange.Physical.Direct.local_vanish
#check KacLandau.Hierarchy.Exchange.Physical.Direct.positive_levels
#check KacLandau.Hierarchy.Exchange.Physical.Direct.unique
#check KacLandau.Hierarchy.Exchange.Physical.ProductEquation.distributional
#check KacLandau.Hierarchy.Exchange.Identify.symmetric
#check KacLandau.Hierarchy.Exchange.Identify.products
#check KacLandau.Hierarchy.Exchange.Identify.identified
#check KacLandau.Hierarchy.Exchange.Identify.extracted
#check KacLandau.Hierarchy.Exchange.Identify.scalar_ramps
#check KacLandau.Hierarchy.Exchange.Identify.cluster_equation
#check KacLandau.Hierarchy.Exchange.Identify.weak_convergence
#check KacLandau.Hierarchy.Exchange.Identify.positive_convergence
#check KacLandau.Hierarchy.Exchange.Identify.representative
#check KacLandau.Hierarchy.Exchange.Identify.fourteen
#check KacLandau.Hierarchy.Exchange.Identify.all_correlations
#check KacLandau.Hierarchy.Exchange.Identify.endpoint
#check KacLandau.Hierarchy.Exchange.Identify.marginal
#check KacLandau.Article.proposition_2_3_hierarchy
#check KacLandau.Article.theorem_1_1_hierarchy
#check KacLandau.Appendix.classical_solvability
#check KacLandau.Appendix.classical_bounded
#check KacLandau.Appendix.enhanced_gaussian
#check KacLandau.Appendix.classical_viscous
#check KacLandau.Parabolic.Interior.EquilibriumEq.gradient
#check KacLandau.Parabolic.Interior.EquilibriumEq.bootstrap
#check KacLandau.Parabolic.Interior.spatial_orders
#check KacLandau.Parabolic.Interior.precise_smooth
#check KacLandau.Parabolic.Interior.classical_space
#check KacLandau.Parabolic.Interior.Differential.positive
#check KacLandau.Parabolic.Interior.short_time
#check KacLandau.Parabolic.Interior.initial_generator
#check KacLandau.Parabolic.Interior.initial_gradient
#check KacLandau.Parabolic.Interior.enhanced_of_limit
#check KacLandau.JointFisher.Angular.Full.spectral
#check KacLandau.JointFisher.Angular.Full.coercive
#check KacLandau.JointFisher.Angular.Full.local_integrable
#check KacLandau.JointFisher.Angular.Full.derivative_le
#check KacLandau.JointFisher.Angular.Full.Trajectory.antitone
#check KacLandau.JointFisher.Angular.Full.local_regularized
#check KacLandau.JointFisher.Angular.Full.soft_frequency
#check KacLandau.JointFisher.Angular.Full.enhanced_antitone
#check KacLandau.JointFisher.Angular.ClassicalMaster.antitone_exchangeable
#check KacLandau.JointFisher.Angular.limit_le_exchangeable
#check KacLandau.IntegratedWeak.jointFisher_of_classical
#check KacLandau.Appendix.classical_entropy_limit
#check KacLandau.JointFisher.Angular.Full.soft_trajectory
#check KacLandau.JointFisher.Angular.Full.soft_flow
#check KacLandau.JointFisher.Recovery.Flow.exists_limit
#check KacLandau.JointFisher.Recovery.Flow.converges
#check KacLandau.JointFisher.Recovery.Flow.fisher_le
#check KacLandau.JointFisher.Recovery.weak_fisher_of_recovery
#check KacLandau.JointFisher.Recovery.upper_approximation
#check KacLandau.JointFisher.Recovery.law_distance
#check KacLandau.JointFisher.Recovery.law_exchange
#check KacLandau.IntegratedWeak.jointFisher_le_exchangeable
#check KacLandau.IntegratedWeak.jointFisher_antitone_exchangeable
#check KacLandau.IntegratedWeak.jointFisher_tensor
#check KacLandau.IntegratedWeak.jointFisher_bound
#check KacLandau.IntegratedWeak.jointScore
#check KacLandau.CbWeak.jointFisher_antitone_exchangeable
#check KacLandau.Appendix.master_jointFisher
#check KacLandau.Appendix.product_classical
#check KacLandau.Article.jointFisher
#check KacLandau.JointFisher.Recovery.exact_recovery
#check KacLandau.JointFisher.Recovery.roots_limit
#check KacLandau.JointFisher.Recovery.strong_score
#check KacLandau.JointFisher.Recovery.weak_root
#check KacLandau.IntegratedWeak.entropy_and_jointFisher

#check KacLandau.HardScale.dilate_fisher
#check KacLandau.HardScale.regularized_scale
#check KacLandau.HardScale.exists_scaled
#check KacLandau.HardScale.adjusted_fisher
#check KacLandau.HardScale.correct_energy
#check KacLandau.HardScale.normal_perturb
#check KacLandau.HardScale.adjust_uniform
#check KacLandau.HardScale.balanced_data
#check KacLandau.HardScale.physical_bounds
#check KacLandau.Hard.L0_quad
#check KacLandau.Hard.L0_inside
#check KacLandau.Hard.L0_outside
#check KacLandau.Hard.inner_trace
#check KacLandau.Hard.exists_initial
#check KacLandau.Hard.strip_identity
#check KacLandau.Hard.strip_jump
#check KacLandau.Hard.separate
#check KacLandau.Hard.scaled_growth
#check KacLandau.Hard.fisher_ae
#check KacLandau.Hard.finite_before
#check KacLandau.Hard.entry_div
#check KacLandau.Hard.flux_div
#check KacLandau.Hard.divergence_eq
#check KacLandau.Appendix.hard_cutoff_admissible
#check KacLandau.Appendix.hard_cutoff_amplification
#check KacLandau.Appendix.hard_cutoff_counterexample
#check KacLandau.Appendix.not_hard_cutoff_antitone

#check KacLandau.Appendix.Printed.exists_core
#check KacLandau.Appendix.Printed.tail_bounds
#check KacLandau.Appendix.Printed.gain
#check KacLandau.Appendix.Printed.baseline_loss
#check KacLandau.Appendix.Printed.initial_gap
#check KacLandau.Appendix.Printed.scaled_increase
#check KacLandau.Appendix.Printed.physical_increase
#check KacLandau.Appendix.Printed.family_exists
#check KacLandau.Appendix.Printed.Family.diverges
#check KacLandau.Appendix.Printed.compact_fisher
#check KacLandau.Appendix.Printed.divergence_eq
#check KacLandau.Appendix.Printed.Family.equation
#check KacLandau.Appendix.Printed.no_uniform_bound
#check KacLandau.Appendix.Printed.witness
#check KacLandau.Appendix.Printed.Rises.integrals
#check KacLandau.Appendix.Printed.fixed_input_counterexample

#print axioms KacLandau.paper
#print axioms KacLandau.Article.bounded_tests
#print axioms KacLandau.Article.sqrt_version
#print axioms KacLandau.Article.coulomb
#print axioms KacLandau.Article.classical_fisher
#print axioms KacLandau.Article.entropy_integrable
#print axioms KacLandau.Article.couplings
#print axioms KacLandau.NormalSystem.transport_formula
#print axioms KacLandau.RootFisher.score
#print axioms KacLandau.WeakPair.square
#print axioms KacLandau.UniqueCb.compact
#print axioms KacLandau.Equilibrium.stationary
#print axioms KacLandau.Equilibrium.family
#print axioms KacLandau.Equilibrium.particle
#print axioms KacLandau.Equilibrium.example_all
#print axioms KacLandau.MaxwellMolecules.well_posed
#print axioms KacLandau.MaxwellMolecules.uniform
#print axioms KacLandau.Article.main_results
#print axioms KacLandau.Article.uniform
#print axioms KacLandau.Article.theorem_1_1
#print axioms KacLandau.Article.corollary_1_3
#print axioms KacLandau.Article.theorem_1_4
#print axioms KacLandau.Article.exists_family
#print axioms KacLandau.SmoothSolution.reference
#print axioms KacLandau.integrated_family_iff
#print axioms KacLandau.exists_particle_law
#print axioms KacLandau.main_results
#print axioms KacLandau.contiguous_and_chaotic
#print axioms KacLandau.theorem_1_1
#print axioms KacLandau.corollary_1_3
#print axioms KacLandau.theorem_1_4
#print axioms KacLandau.Reference.pair_estimate
#print axioms KacLandau.uniform_fisher
#print axioms KacLandau.Article.theorem_1_1_duality
#print axioms KacLandau.Article.proposition_2_2
#print axioms KacLandau.Article.proposition_2_3_weak_star
#print axioms KacLandau.Article.proposition_2_3
#print axioms KacLandau.Duality.identity
#print axioms KacLandau.Cluster.lemma_2_4
#print axioms KacLandau.Reference.directedKernel_eq
#print axioms KacLandau.Reference.directed_cancellation
#print axioms KacLandau.directed_tensor_defect
#print axioms KacLandau.Duality.derivative_integrable
#print axioms KacLandau.Cluster.expansion
#print axioms KacLandau.Cluster.centered
#print axioms KacLandau.Cluster.orthogonal
#print axioms KacLandau.Cluster.parseval
#print axioms KacLandau.Cluster.restrict_norm
#print axioms KacLandau.Duality.signed_terminal
#print axioms KacLandau.Duality.variance_limit
#print axioms KacLandau.backward_limit
#print axioms KacLandau.Duality.concentration
#print axioms KacLandau.Article.duality
#print axioms KacLandau.Duality.initial_pairing
#print axioms KacLandau.Represents.weak
#print axioms KacLandau.Represents.signed_weak
#print axioms KacLandau.volume_backward_limit
#print axioms KacLandau.Duality.product_limit
#print axioms KacLandau.Hierarchy.contrast_quadratic
#print axioms KacLandau.Hierarchy.marginal_count
#print axioms KacLandau.Hierarchy.contrast_rhs
#print axioms KacLandau.Hierarchy.correlation_hierarchy
#print axioms KacLandau.Hierarchy.marginal_test
#print axioms KacLandau.Hierarchy.product_domain
#print axioms KacLandau.Hierarchy.mixed_time
#print axioms KacLandau.Hierarchy.marginal_weak
#print axioms KacLandau.Hierarchy.cumulant_weak
#print axioms KacLandau.Hierarchy.finite_hierarchy
#print axioms KacLandau.Hierarchy.external_kernel
#print axioms KacLandau.Hierarchy.weak_time
#print axioms KacLandau.Hierarchy.distributional_limit
#print axioms KacLandau.Hierarchy.marginal_terminal
#print axioms KacLandau.Hierarchy.cumulant_terminal
#print axioms KacLandau.Hierarchy.terminalScaled_eq
#print axioms KacLandau.Hierarchy.terminalScaled_memLp
#print axioms KacLandau.Hierarchy.lemma_4_4
#print axioms KacLandau.Hierarchy.terminal_l2
#print axioms KacLandau.Hierarchy.sameLevel_bound
#print axioms KacLandau.Hierarchy.higherLevel_bound
#print axioms KacLandau.Hierarchy.diffusionCost_nonneg
#print axioms KacLandau.Hierarchy.production_lower
#print axioms KacLandau.Hierarchy.energy_uniqueness
#print axioms KacLandau.Hierarchy.interaction_control
#print axioms KacLandau.Hierarchy.derivative_of_testPair
#print axioms KacLandau.Hierarchy.VariationalSolution.balance
#print axioms KacLandau.Hierarchy.uniqueness_of_balance
#print axioms KacLandau.Hierarchy.uniqueness_of_variational
#print axioms KacLandau.Hierarchy.vanishing_of_finalData
#print axioms KacLandau.Hierarchy.Scaling.coefficient_limit
#print axioms KacLandau.Hierarchy.Scaling.twoHigher_limit
#print axioms KacLandau.Hierarchy.Scaling.tested_limit
#print axioms KacLandau.Hierarchy.Scaling.correlationRhs_limit
#print axioms KacLandau.Hierarchy.Compactness.simultaneous
#print axioms KacLandau.Hierarchy.Compactness.weighted
#print axioms KacLandau.Hierarchy.Compactness.projected_control
#print axioms KacLandau.Hierarchy.Compactness.cluster_subsequence
#print axioms KacLandau.Hierarchy.Compactness.lemma_2_5
#print axioms KacLandau.Hierarchy.Compactness.terminal_weak
#print axioms KacLandau.Hierarchy.Compactness.full_sequence
#print axioms KacLandau.Wiener.finite_law
#print axioms KacLandau.Wiener.brownian
#print axioms KacLandau.Wiener.measurable_version
#print axioms KacLandau.Wiener.paths
#print axioms KacLandau.Wiener.channels
#print axioms KacLandau.Article.all_positive_levels
#print axioms KacLandau.SDE.iid_source
#print axioms KacLandau.SDE.random_diagonal
#print axioms KacLandau.Article.sde
#print axioms KacLandau.SDE.sigma_psd
#print axioms KacLandau.SDE.sigma_covariance
#print axioms KacLandau.SDE.generator_eq_master
#print axioms KacLandau.SDE.Z_brownian
#print axioms KacLandau.SDE.independent_grids
#print axioms KacLandau.SDE.ItoExpansion.momentum_energy
#print axioms KacLandau.SDE.ItoExpansion.particle_equation
#print axioms KacLandau.SDE.ItoExpansion.master_equation
#print axioms KacLandau.SDE.single_particle_master
#print axioms KacLandau.SDE.stationary_diagonal
#print axioms KacLandau.Domain.edge_integrable
#print axioms KacLandau.Barrier.regularized_lOne
#print axioms KacLandau.Barrier.Along.compact
#print axioms KacLandau.Barrier.Along.uniform
#print axioms KacLandau.Barrier.Approximation.exists_limit
#print axioms KacLandau.Barrier.Approximation.converges
#print axioms KacLandau.Barrier.maximum_principle
#print axioms KacLandau.Barrier.ClassicalSolution.unique
#print axioms KacLandau.Barrier.ClassicalSolution.weak
#print axioms KacLandau.Barrier.proposition_A_1
#print axioms KacLandau.Barrier.ClassicalSolution.energy_identity
#print axioms KacLandau.Barrier.entropy_lower
#print axioms KacLandau.Barrier.Entropy.production_eq_cartesian
#print axioms KacLandau.Barrier.Entropy.production_eq_root
#print axioms KacLandau.Barrier.Entropy.Convergence.lower
#print axioms KacLandau.Barrier.Entropy.classical_entropy
#print axioms KacLandau.Appendix.printed_mass_lower
#print axioms KacLandau.Appendix.printed_mass_obstruction
#print axioms KacLandau.Appendix.initial_regularization
#print axioms KacLandau.Appendix.InitialApproximation.tensor_lOne
#print axioms KacLandau.Appendix.InitialApproximation.tensor_gaussian
#print axioms KacLandau.Appendix.InitialApproximation.limit
#print axioms KacLandau.Appendix.weak_from_classical
#print axioms KacLandau.IntegratedWeak.invariant_law
#print axioms KacLandau.IntegratedWeak.momentum_energy_law
#print axioms KacLandau.IntegratedWeak.momentum_mean
#print axioms KacLandau.IntegratedWeak.momentum_energy
#print axioms KacLandau.IntegratedWeak.product_momentum_energy
#print axioms KacLandau.IntegratedWeak.normal_system
#print axioms KacLandau.Hierarchy.Rows.split
#print axioms KacLandau.Hierarchy.Rows.fourteen
#print axioms KacLandau.Hierarchy.Rows.derivative
#print axioms KacLandau.Hierarchy.Rows.scale_eq
#print axioms KacLandau.Hierarchy.Rows.term_limit
#print axioms KacLandau.Hierarchy.Rows.sum_limit
#print axioms KacLandau.Hierarchy.Rows.mp_fill
#print axioms KacLandau.Hierarchy.Rows.project_l2
#print axioms KacLandau.Hierarchy.Rows.project_pair
#print axioms KacLandau.Hierarchy.Rows.weights
#print axioms KacLandau.Hierarchy.Rows.integrated_terms
#print axioms KacLandau.Hierarchy.Rows.singular_terms
#print axioms KacLandau.Hierarchy.Rows.average_major
#print axioms KacLandau.Hierarchy.Rows.projected_slice
#print axioms KacLandau.Hierarchy.Rows.SymmetricSlice.sym
#print axioms KacLandau.Hierarchy.Rows.reduced_terms
#print axioms KacLandau.Hierarchy.Rows.diffusion_square
#print axioms KacLandau.Hierarchy.Rows.cross_square
#print axioms KacLandau.Hierarchy.Rows.drift_test
#print axioms KacLandau.Hierarchy.Rows.weightedEdge_identity
#print axioms KacLandau.Hierarchy.Rows.weightedEdge_reference
#print axioms KacLandau.Hierarchy.Rows.weightedEdge_ibp
#print axioms KacLandau.Hierarchy.Rows.adjoint_edge_table
#print axioms KacLandau.Hierarchy.Rows.adjoint_master
#print axioms KacLandau.Hierarchy.Rows.adjoint_test
#print axioms KacLandau.Hierarchy.Rows.SmoothTest.separable
#print axioms KacLandau.Hierarchy.Rows.adjoint_terms
#print axioms KacLandau.Hierarchy.Rows.fourteen_limits
#print axioms KacLandau.Hierarchy.Rows.time_integrable
#print axioms KacLandau.Hierarchy.Rows.endpoint_ramps
#print axioms KacLandau.Hierarchy.Trace.distributional_trace
#print axioms KacLandau.Hierarchy.Trace.Integrated.balance
#print axioms KacLandau.Hierarchy.Trace.LocalTests.trace
#print axioms KacLandau.Hierarchy.Trace.hierarchy_sequence
#print axioms KacLandau.Hierarchy.Bridge.prefix_limit
#print axioms KacLandau.Hierarchy.Bridge.ramp_convergence
#print axioms KacLandau.Hierarchy.Bridge.signed_tests
#print axioms KacLandau.Hierarchy.Bridge.product_domination
#print axioms KacLandau.Hierarchy.Bridge.sequence
#print axioms KacLandau.Hierarchy.Bridge.endpoint
#print axioms KacLandau.Hierarchy.Version.symmetric_version
#print axioms KacLandau.Hierarchy.Version.lift_scaled
#print axioms KacLandau.Hierarchy.trace_variational
#print axioms KacLandau.Hierarchy.strong_trace
#print axioms KacLandau.Hierarchy.realized_profile
#print axioms KacLandau.Hierarchy.StrongProfile.tests
#print axioms KacLandau.Hierarchy.TestsLimit_unique
#print axioms KacLandau.Hierarchy.regular_limit
#print axioms KacLandau.Hierarchy.hierarchy_limits
#print axioms KacLandau.Hierarchy.joint_extraction
#print axioms KacLandau.Hierarchy.trace_integrated
#print axioms KacLandau.Hierarchy.representatives_of_tests
#print axioms KacLandau.Hierarchy.joint_sequence
#print axioms KacLandau.Hierarchy.realized_sequence
#print axioms KacLandau.Hierarchy.integrals_eq
#print axioms KacLandau.Hierarchy.hierarchy_integrals
#print axioms KacLandau.SDE.Approx.exists_path_solution
#print axioms KacLandau.SDE.Approx.exists_martingale_law
#print axioms KacLandau.SDE.Approx.PathSolution.particle_drift
#print axioms KacLandau.SDE.Approx.PathSolution.particle_covariance
#print axioms KacLandau.SDE.Approx.PathSolution.mean_square
#print axioms KacLandau.SDE.Approx.PathSolution.test_continuity
#print axioms KacLandau.SDE.Approx.vanishing_jumps
#print axioms KacLandau.SDE.Approx.PathSolution.uniform_fourth
#print axioms KacLandau.SDE.Approx.PathSolution.continuous_paths
#print axioms KacLandau.SDE.Approx.velocity_joint
#print axioms KacLandau.SDE.Approx.exists_continuous_process
#print axioms KacLandau.SDE.Approx.PathSolution.generator_integrable
#print axioms KacLandau.SDE.Approx.PathSolution.compensated_identity
#print axioms KacLandau.Barrier.Entropy.gaussian_balance
#print axioms KacLandau.Barrier.Entropy.entropy_inequality
#print axioms KacLandau.Barrier.Entropy.identify_cartesian
#print axioms KacLandau.Barrier.Entropy.cartesian_inequality
#print axioms KacLandau.Appendix.InitialApproximation.joint_limit
#print axioms KacLandau.Appendix.prepared_data
#print axioms KacLandau.Appendix.Prepared.bounded_limit
#print axioms KacLandau.Appendix.weak_entropy_from_classical
#print axioms KacLandau.Appendix.uniform_entropy_bound
#print axioms KacLandau.SDE.Approx.natural_history
#print axioms KacLandau.SDE.Approx.PathSolution.martingale_of_modification
#print axioms KacLandau.SDE.Approx.exists_martingale_process
#print axioms KacLandau.Hierarchy.Bridge.ramp_of_terms
#print axioms KacLandau.Hierarchy.Bridge.endpoint_of_products
#print axioms KacLandau.Hierarchy.Bridge.local_endpoint
#print axioms KacLandau.Barrier.Entropy.score_of_variational
#print axioms KacLandau.Barrier.Entropy.weakScore_exists
#print axioms KacLandau.Barrier.Entropy.minimal_score
#print axioms KacLandau.Barrier.Entropy.weak_scores
#print axioms KacLandau.Barrier.Entropy.weak_pairing_continuous
#print axioms KacLandau.Barrier.Entropy.scores_on_interval
#print axioms KacLandau.Appendix.weak_score_solution
#print axioms KacLandau.Hierarchy.SpatialRows.angle_pair
#print axioms KacLandau.Hierarchy.SpatialRows.edge_draw
#print axioms KacLandau.Hierarchy.SpatialRows.edge_vanish
#print axioms KacLandau.Hierarchy.SpatialRows.cancellation
#print axioms KacLandau.Hierarchy.SpatialRows.Placement.internal
#print axioms KacLandau.Hierarchy.SpatialRows.Placement.mixed
#print axioms KacLandau.Hierarchy.SpatialRows.Placement.external
#print axioms KacLandau.Hierarchy.SpatialRows.Placement.time_block
#print axioms KacLandau.Hierarchy.SpatialRows.signed_table
#print axioms KacLandau.Hierarchy.SpatialRows.Placement.split
#print axioms KacLandau.Hierarchy.Bridge.spatial_identity
#print axioms KacLandau.Hierarchy.Bridge.patch
#print axioms KacLandau.Hierarchy.Bridge.PatchIdentity.weak_trace
#print axioms KacLandau.Hierarchy.Bridge.WeakTrace.regular
#print axioms KacLandau.Hierarchy.Bridge.WeakTrace.distribution
#print axioms KacLandau.Hierarchy.Bridge.WeakTrace.up_to_terminal
#print axioms KacLandau.Hierarchy.Bridge.WeakTrace.terminal_average
#print axioms KacLandau.Hierarchy.Bridge.WeakTrace.essential
#print axioms KacLandau.Hierarchy.Bridge.ProductTraces.weak_terminal
#print axioms KacLandau.Hierarchy.Bridge.ProductTraces.test_pair
#print axioms KacLandau.Hierarchy.Bridge.PatchIdentity.endpoint
#print axioms KacLandau.Hierarchy.Bridge.LocalLimit.moving_average
#print axioms KacLandau.Hierarchy.Bridge.energy_of_integrated
#print axioms KacLandau.Hierarchy.Bridge.patch_sequence
#print axioms KacLandau.Hierarchy.Bridge.zero_time
#print axioms KacLandau.Hierarchy.Bridge.zero_terminal
#print axioms KacLandau.Hierarchy.Bridge.zero_ramp
#print axioms KacLandau.Hierarchy.Bridge.PatchIdentity.zero_ramps
#print axioms KacLandau.Hierarchy.Bridge.PatchIdentity.zero_trace
#print axioms KacLandau.Hierarchy.Bridge.original_limit
#print axioms KacLandau.Hierarchy.Bridge.restrict_tests
#print axioms KacLandau.Hierarchy.Bridge.intermediate_ramp
#print axioms KacLandau.Hierarchy.Bridge.interior_limit
#print axioms KacLandau.Hierarchy.Bridge.regular_products
#print axioms KacLandau.Hierarchy.Bridge.Interior.at_time
#print axioms KacLandau.Hierarchy.Bridge.lifted_tests
#print axioms KacLandau.Hierarchy.Bridge.spatial_identification
#print axioms KacLandau.Hierarchy.Bridge.Interior.slices
#print axioms KacLandau.Hierarchy.Bridge.SlicesAt.products
#print axioms KacLandau.Hierarchy.Bridge.SlicesAt.continuous
#print axioms KacLandau.Hierarchy.Bridge.SlicesAt.terminal
#print axioms KacLandau.Hierarchy.Bridge.regular_limit
#print axioms KacLandau.Hierarchy.Bridge.LocalLimit.frame
#print axioms KacLandau.Hierarchy.Bridge.Frame.projection
#print axioms KacLandau.Hierarchy.Bridge.Frame.tail
#print axioms KacLandau.Hierarchy.Bridge.Frame.finite
#print axioms KacLandau.Hierarchy.Bridge.Frame.pythagoras
#print axioms KacLandau.Hierarchy.Bridge.Frame.projected_estimate
#print axioms KacLandau.Hierarchy.Bridge.Frame.best
#print axioms KacLandau.Hierarchy.Bridge.System.dense_of_linear
#print axioms KacLandau.Hierarchy.Bridge.System.tail
#print axioms KacLandau.Hierarchy.Bridge.measurable_energy_uniqueness
#print axioms KacLandau.Hierarchy.Bridge.vanish_of_approximation
#print axioms KacLandau.Hierarchy.Bridge.projected_sequence
#print axioms KacLandau.SDE.MartingaleSystem.product_martingale
#print axioms KacLandau.SDE.MartingaleSystem.conditional_isometry
#print axioms KacLandau.SDE.MartingaleSystem.exists_decomposition
#print axioms KacLandau.SDE.Approx.exists_isometric_process
#print axioms KacLandau.SDE.Driver.exists_wiener_integral
#print axioms KacLandau.SDE.Driver.exists_completed_process
#print axioms KacLandau.SDE.Driver.exists_ordered_process
#print axioms KacLandau.SDE.Driver.ordered_coefficient
#print axioms KacLandau.SDE.Driver.particleRow_component
#print axioms KacLandau.SDE.Driver.WienerIntegral.completed_isometry
#print axioms KacLandau.SDE.Driver.WienerIntegral.completed_covariance
#print axioms KacLandau.SDE.Driver.WienerIntegral.representation
#print axioms KacLandau.SDE.Driver.WienerIntegral.conditional_gaussian
#print axioms KacLandau.SDE.Driver.WienerIntegral.conditional_characteristic
#print axioms KacLandau.SDE.Driver.WienerIntegral.conditional_fourier
#print axioms KacLandau.SDE.Driver.WienerIntegral.conditional_mean
#print axioms KacLandau.SDE.Driver.WienerIntegral.conditional_covariance
#print axioms KacLandau.SDE.Driver.WienerIntegral.observable_increment
#print axioms KacLandau.SDE.Driver.WienerIntegral.pairPath_skew
#print axioms KacLandau.SDE.Driver.WienerIntegral.pairPath_diag
#print axioms KacLandau.SDE.Driver.WienerIntegral.ordered_covariance
#print axioms KacLandau.SDE.Driver.WienerIntegral.pair_increment
#print axioms KacLandau.SDE.Driver.WienerIntegral.ordered_test
#print axioms KacLandau.SDE.Driver.WienerIntegral.localized_particle
#print axioms KacLandau.SDE.Driver.WienerIntegral.particle_integral
#print axioms KacLandau.SDE.Driver.WienerIntegral.candidate_distance
#print axioms KacLandau.SDE.Driver.WienerIntegral.candidate_continuous
#print axioms KacLandau.SDE.Driver.WienerIntegral.ordered_particle_sum
#print axioms KacLandau.Barrier.Entropy.Root.angular_root
#print axioms KacLandau.Barrier.Entropy.Root.root_from_score
#print axioms KacLandau.Barrier.Entropy.Root.projected_root
#print axioms KacLandau.Barrier.Entropy.Root.ProjectedRoot.test
#print axioms KacLandau.Appendix.weak_root_solution
#print axioms KacLandau.Appendix.projected_root_solution
#print axioms KacLandau.Appendix.exists_entropy_le_initial
#print axioms KacLandau.UniqueIntegrated.entropy_antitone
#print axioms KacLandau.Appendix.correlated_projected_solution
#print axioms KacLandau.UniqueIntegrated.projected_dissipation
#print axioms KacLandau.IntegratedWeak.stationary_of_entropy
#print axioms KacLandau.IntegratedWeak.maxwellian_of_entropy

#print axioms KacLandau.SmoothSolution.strictly_positive
#print axioms KacLandau.Expansion.propagate
#print axioms KacLandau.CbWeak.unique_master
#print axioms KacLandau.Appendix.well_posed
#print axioms KacLandau.Article.uniform_of_weak
#print axioms KacLandau.Article.uniform_of_cb
#print axioms KacLandau.Article.sde_exists
#print axioms KacLandau.Article.sde_family
#print axioms KacLandau.Hierarchy.Bridge.countable_products
#print axioms KacLandau.Hierarchy.Bridge.independent_slice
#print axioms KacLandau.Hierarchy.Bridge.frame_nonsingular
#print axioms KacLandau.Hierarchy.Bridge.exhaustion
#print axioms KacLandau.Hierarchy.Bridge.universal_projection
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.integrated_error
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.approximates
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.mixed
#print axioms KacLandau.Hierarchy.Bridge.projection_terms
#print axioms KacLandau.Hierarchy.Bridge.projection_limit
#print axioms KacLandau.Hierarchy.Bridge.liftedRate_eq
#print axioms KacLandau.Hierarchy.Bridge.WeakStrip.tail
#print axioms KacLandau.Hierarchy.Bridge.strip_uniqueness
#print axioms KacLandau.Hierarchy.Bridge.strip_vanish
#print axioms KacLandau.Hierarchy.Bridge.vanish_of_adjoint
#print axioms KacLandau.Hierarchy.Bridge.energy_sequence
#print axioms KacLandau.Hierarchy.Difference.integrate_lower
#print axioms KacLandau.Hierarchy.Difference.dual_tail
#print axioms KacLandau.SDE.Driver.Levy.Hyp.characteristic
#print axioms KacLandau.SDE.Driver.ArrayLaw.of_cf
#print axioms KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.law_eq
#print axioms KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.future_path
#print axioms KacLandau.SDE.Driver.ArrayLaw.IncrementsLaw.initial_indep
#print axioms KacLandau.SDE.Driver.exists_mesh_process
#print axioms KacLandau.SDE.Driver.exists_brownian_process
#print axioms KacLandau.SDE.Driver.WienerIntegral.continuous_modification
#print axioms KacLandau.SDE.Driver.WienerIntegral.characteristic
#print axioms KacLandau.SDE.Driver.WienerIntegral.increments_law
#print axioms KacLandau.SDE.Driver.WienerIntegral.brownian_channels
#print axioms KacLandau.SDE.Driver.WienerIntegral.exists_joint_brownian
#print axioms KacLandau.SDE.Driver.WienerIntegral.MeshSolution.antisymmetric_brownian
#print axioms KacLandau.SDE.Driver.WienerIntegral.compact_limit
#print axioms KacLandau.SDE.Driver.WienerIntegral.unrestricted_limit
#print axioms KacLandau.SDE.Driver.WienerIntegral.particle_limit
#print axioms KacLandau.SDE.Driver.WienerIntegral.ordered_limit
#print axioms KacLandau.Barrier.Entropy.Root.Uniqueness.commutator
#print axioms KacLandau.Barrier.Entropy.Root.Uniqueness.patch_energy
#print axioms KacLandau.Barrier.Entropy.Root.Uniqueness.avg_cost
#print axioms KacLandau.IntegratedWeak.same_density
#print axioms KacLandau.IntegratedWeak.unique_master
#print axioms KacLandau.IntegratedWeak.entropy_antitone
#print axioms KacLandau.IntegratedWeak.interval_cost
#print axioms KacLandau.IntegratedWeak.cost_bound
#print axioms KacLandau.IntegratedWeak.entropy_with_dissipation
#print axioms KacLandau.IntegratedWeak.projected_dissipation
#print axioms KacLandau.IntegratedWeak.uniform_bounded_tests
#print axioms KacLandau.Barrier.Approximation.full_limit
#print axioms KacLandau.Appendix.InitialApproximation.full_limit

#print axioms KacLandau.Barrier.Sizes.regularized_lOne
#print axioms KacLandau.Barrier.Viscous.compact
#print axioms KacLandau.Barrier.Viscous.exists_limit
#print axioms KacLandau.Barrier.Viscous.converges
#print axioms KacLandau.Barrier.continuum_converges
#print axioms KacLandau.Barrier.continuum_limit
#print axioms KacLandau.Appendix.regularized_law_of_size
#print axioms KacLandau.Appendix.classical_continuum_limit
#print axioms KacLandau.Appendix.product_continuum

#print axioms KacLandau.Hierarchy.Bridge.same_meas
#print axioms KacLandau.Hierarchy.Bridge.higher_meas
#print axioms KacLandau.Hierarchy.Bridge.same_diff
#print axioms KacLandau.Hierarchy.Bridge.higher_diff
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.kernel_projection
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.split_integral
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.differential_limit
#print axioms KacLandau.Hierarchy.Bridge.Exhaustive.tail_of_sign
#print axioms KacLandau.Hierarchy.Bridge.vanish_of_sign
#print axioms KacLandau.Hierarchy.Bridge.projected_energy_limit

#print axioms KacLandau.Spatial.mixed_raw_marginal
#print axioms KacLandau.PDF.jointFisher_eq_score
#print axioms KacLandau.JointFisher.finite_iff
#print axioms KacLandau.InitialScore.tensor_jointFisher
#print axioms KacLandau.IntegratedWeak.jointFisher_antitone
#print axioms KacLandau.IntegratedWeak.jointScore_bound
#print axioms KacLandau.IntegratedWeak.tensor_jointScore
#print axioms KacLandau.IntegratedWeak.shiftFisher_antitone
#print axioms KacLandau.IntegratedWeak.common_score
#print axioms KacLandau.JointFisher.Angular.ClassicalMaster.antitone
#print axioms KacLandau.JointFisher.Angular.limit_le
#print axioms KacLandau.Hierarchy.Bridge.Moll.comm_bound
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.gradient_estimate
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.weak_derivative
#print axioms KacLandau.Hierarchy.Bridge.Moll.regularize_strong
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.strong_gradient
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.renormalized
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.identity
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.renormalized_inequality
#print axioms KacLandau.Hierarchy.Bridge.Moll.Local.landau_inequality
#print axioms KacLandau.Hierarchy.Bridge.Moll.Equation.localize
#print axioms KacLandau.Hierarchy.Bridge.Moll.Equation.landau
#print axioms KacLandau.Hierarchy.Bridge.Moll.LocalField.of_restrict
#print axioms KacLandau.Hierarchy.Exchange.charge_schur
#print axioms KacLandau.Hierarchy.Exchange.divergence_bound
#print axioms KacLandau.Hierarchy.Exchange.divergence_weak
#print axioms KacLandau.Hierarchy.Exchange.bilinear_test
#print axioms KacLandau.Hierarchy.Exchange.adjoint
#print axioms KacLandau.Hierarchy.Exchange.rates
#print axioms KacLandau.Hierarchy.Exchange.source_lower
#print axioms KacLandau.Hierarchy.Exchange.drag_integrable
#print axioms KacLandau.Hierarchy.Exchange.boundary_small
#print axioms KacLandau.Hierarchy.Exchange.tensor_transport
#print axioms KacLandau.Hierarchy.Exchange.tensor_transport_int
#print axioms KacLandau.Hierarchy.Exchange.Patch.truncated
#print axioms KacLandau.Hierarchy.Exchange.Distribution.tail
#print axioms KacLandau.Hierarchy.Exchange.LinearSystem.unique
#print axioms KacLandau.Hierarchy.Exchange.LinearSystem.differential
#print axioms KacLandau.Hierarchy.Exchange.nonnegative
#print axioms KacLandau.Appendix.classical_invariant
#print axioms KacLandau.Appendix.classical_small
#print axioms KacLandau.Appendix.classical_one
#print axioms KacLandau.Appendix.viscous_family
#print axioms KacLandau.Appendix.product_viscous_family
#print axioms KacLandau.Appendix.strong_viscous
#print axioms KacLandau.Appendix.strong_gaussian
#print axioms KacLandau.Appendix.strong_master
#print axioms KacLandau.Appendix.strong_viscosity_limit
#print axioms KacLandau.Appendix.strong_product_viscosity
#print axioms KacLandau.Appendix.cutoff_slope_impossible
#print axioms KacLandau.Appendix.profile_slope_impossible
#print axioms KacLandau.Appendix.soft_smooth
#print axioms KacLandau.Appendix.soft_slope_formula
#print axioms KacLandau.Appendix.soft_slope
#print axioms KacLandau.Appendix.soft_limit
#print axioms KacLandau.Hierarchy.Exchange.LinearSystem.all_levels
#print axioms KacLandau.Hierarchy.Exchange.place_mp
#print axioms KacLandau.Hierarchy.PhysicalBound.joint_convolution
#print axioms KacLandau.Hierarchy.Exchange.physical_extension
#print axioms KacLandau.Hierarchy.Exchange.density_probe
#print axioms KacLandau.Hierarchy.Exchange.Physical.source_norm
#print axioms KacLandau.Hierarchy.Exchange.Physical.source_linear
#print axioms KacLandau.Hierarchy.Exchange.Physical.localize_weight
#print axioms KacLandau.Hierarchy.Exchange.Physical.charge_tendsto_spatial
#print axioms KacLandau.Hierarchy.Exchange.Physical.realize
#print axioms KacLandau.Hierarchy.Exchange.Physical.represent
#print axioms KacLandau.Hierarchy.Exchange.Physical.forcing_lp
#print axioms KacLandau.Hierarchy.Exchange.Physical.Weak.localize
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.weak
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.system
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.positive_levels
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.unique
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.differential
#print axioms KacLandau.Hierarchy.Exchange.Physical.Distributional.nonnegative

#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.cancel
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.young
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.section_sign
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.slot_sign
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.smooth_sign
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.thermal_limit
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.weak_sign
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.balance
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.heat_bound
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.source_limit
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.adjusted_limit
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.tail
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.differential
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.projected
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.local_vanish
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.positive_levels
#print axioms KacLandau.Hierarchy.Exchange.Physical.Direct.unique
#print axioms KacLandau.Hierarchy.Exchange.Physical.ProductEquation.distributional
#print axioms KacLandau.Hierarchy.Exchange.Identify.symmetric
#print axioms KacLandau.Hierarchy.Exchange.Identify.products
#print axioms KacLandau.Hierarchy.Exchange.Identify.identified
#print axioms KacLandau.Hierarchy.Exchange.Identify.extracted
#print axioms KacLandau.Hierarchy.Exchange.Identify.scalar_ramps
#print axioms KacLandau.Hierarchy.Exchange.Identify.cluster_equation
#print axioms KacLandau.Hierarchy.Exchange.Identify.weak_convergence
#print axioms KacLandau.Hierarchy.Exchange.Identify.positive_convergence
#print axioms KacLandau.Hierarchy.Exchange.Identify.representative
#print axioms KacLandau.Hierarchy.Exchange.Identify.fourteen
#print axioms KacLandau.Hierarchy.Exchange.Identify.all_correlations
#print axioms KacLandau.Hierarchy.Exchange.Identify.endpoint
#print axioms KacLandau.Hierarchy.Exchange.Identify.marginal
#print axioms KacLandau.Article.proposition_2_3_hierarchy
#print axioms KacLandau.Article.theorem_1_1_hierarchy
#print axioms KacLandau.Appendix.classical_solvability
#print axioms KacLandau.Appendix.classical_bounded
#print axioms KacLandau.Appendix.enhanced_gaussian
#print axioms KacLandau.Appendix.classical_viscous
#print axioms KacLandau.Parabolic.Interior.EquilibriumEq.gradient
#print axioms KacLandau.Parabolic.Interior.EquilibriumEq.bootstrap
#print axioms KacLandau.Parabolic.Interior.spatial_orders
#print axioms KacLandau.Parabolic.Interior.precise_smooth
#print axioms KacLandau.Parabolic.Interior.classical_space
#print axioms KacLandau.Parabolic.Interior.Differential.positive
#print axioms KacLandau.Parabolic.Interior.short_time
#print axioms KacLandau.Parabolic.Interior.initial_generator
#print axioms KacLandau.Parabolic.Interior.initial_gradient
#print axioms KacLandau.Parabolic.Interior.enhanced_of_limit
#print axioms KacLandau.JointFisher.Angular.Full.spectral
#print axioms KacLandau.JointFisher.Angular.Full.coercive
#print axioms KacLandau.JointFisher.Angular.Full.local_integrable
#print axioms KacLandau.JointFisher.Angular.Full.derivative_le
#print axioms KacLandau.JointFisher.Angular.Full.Trajectory.antitone
#print axioms KacLandau.JointFisher.Angular.Full.local_regularized
#print axioms KacLandau.JointFisher.Angular.Full.soft_frequency
#print axioms KacLandau.JointFisher.Angular.Full.enhanced_antitone
#print axioms KacLandau.JointFisher.Angular.ClassicalMaster.antitone_exchangeable
#print axioms KacLandau.JointFisher.Angular.limit_le_exchangeable
#print axioms KacLandau.IntegratedWeak.jointFisher_of_classical
#print axioms KacLandau.Appendix.classical_entropy_limit
#print axioms KacLandau.JointFisher.Angular.Full.soft_trajectory
#print axioms KacLandau.JointFisher.Angular.Full.soft_flow
#print axioms KacLandau.JointFisher.Recovery.Flow.exists_limit
#print axioms KacLandau.JointFisher.Recovery.Flow.converges
#print axioms KacLandau.JointFisher.Recovery.Flow.fisher_le
#print axioms KacLandau.JointFisher.Recovery.weak_fisher_of_recovery
#print axioms KacLandau.JointFisher.Recovery.upper_approximation
#print axioms KacLandau.JointFisher.Recovery.law_distance
#print axioms KacLandau.JointFisher.Recovery.law_exchange
#print axioms KacLandau.IntegratedWeak.jointFisher_le_exchangeable
#print axioms KacLandau.IntegratedWeak.jointFisher_antitone_exchangeable
#print axioms KacLandau.IntegratedWeak.jointFisher_tensor
#print axioms KacLandau.IntegratedWeak.jointFisher_bound
#print axioms KacLandau.IntegratedWeak.jointScore
#print axioms KacLandau.CbWeak.jointFisher_antitone_exchangeable
#print axioms KacLandau.Appendix.master_jointFisher
#print axioms KacLandau.Appendix.product_classical
#print axioms KacLandau.Article.jointFisher
#print axioms KacLandau.JointFisher.Recovery.exact_recovery
#print axioms KacLandau.JointFisher.Recovery.roots_limit
#print axioms KacLandau.JointFisher.Recovery.strong_score
#print axioms KacLandau.JointFisher.Recovery.weak_root
#print axioms KacLandau.IntegratedWeak.entropy_and_jointFisher

#print axioms KacLandau.HardScale.dilate_fisher
#print axioms KacLandau.HardScale.regularized_scale
#print axioms KacLandau.HardScale.exists_scaled
#print axioms KacLandau.HardScale.adjusted_fisher
#print axioms KacLandau.HardScale.correct_energy
#print axioms KacLandau.HardScale.normal_perturb
#print axioms KacLandau.HardScale.adjust_uniform
#print axioms KacLandau.HardScale.balanced_data
#print axioms KacLandau.HardScale.physical_bounds
#print axioms KacLandau.Hard.L0_quad
#print axioms KacLandau.Hard.L0_inside
#print axioms KacLandau.Hard.L0_outside
#print axioms KacLandau.Hard.inner_trace
#print axioms KacLandau.Hard.exists_initial
#print axioms KacLandau.Hard.strip_identity
#print axioms KacLandau.Hard.strip_jump
#print axioms KacLandau.Hard.separate
#print axioms KacLandau.Hard.scaled_growth
#print axioms KacLandau.Hard.fisher_ae
#print axioms KacLandau.Hard.finite_before
#print axioms KacLandau.Hard.entry_div
#print axioms KacLandau.Hard.flux_div
#print axioms KacLandau.Hard.divergence_eq
#print axioms KacLandau.Appendix.hard_cutoff_admissible
#print axioms KacLandau.Appendix.hard_cutoff_amplification
#print axioms KacLandau.Appendix.hard_cutoff_counterexample
#print axioms KacLandau.Appendix.not_hard_cutoff_antitone

#print axioms KacLandau.Appendix.Printed.exists_core
#print axioms KacLandau.Appendix.Printed.tail_bounds
#print axioms KacLandau.Appendix.Printed.gain
#print axioms KacLandau.Appendix.Printed.baseline_loss
#print axioms KacLandau.Appendix.Printed.initial_gap
#print axioms KacLandau.Appendix.Printed.scaled_increase
#print axioms KacLandau.Appendix.Printed.physical_increase
#print axioms KacLandau.Appendix.Printed.family_exists
#print axioms KacLandau.Appendix.Printed.Family.diverges
#print axioms KacLandau.Appendix.Printed.compact_fisher
#print axioms KacLandau.Appendix.Printed.divergence_eq
#print axioms KacLandau.Appendix.Printed.Family.equation
#print axioms KacLandau.Appendix.Printed.no_uniform_bound
#print axioms KacLandau.Appendix.Printed.witness
#print axioms KacLandau.Appendix.Printed.Rises.integrals
#print axioms KacLandau.Appendix.Printed.fixed_input_counterexample

section
open KacLandau.Article
variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
  (h : SmoothSolution γ M f a) (sys : IntegratedFamily γ T (f 0) F)
  (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (hT : 0 < T)
  (t : ℝ) (ht : t ∈ Icc 0 T) (k : ℕ) (hk : 1 ≤ k)
include h sys info moment hT ht

include hk in
example (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    Tendsto (fun n => ∫ x : Config k, ((F n t).marginal (f t) k x - (f t).tensor k x) *
      ∏ i, φ (x i)) atTop (𝓝 0) :=
  Article.theorem_1_1 h sys info moment hT t ht k hk φ d c

include hk in
example :
    Tendsto (fun n => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k)) atTop (𝓝 0) :=
  Article.corollary_1_3 h sys info moment hT t ht k hk

example :
    Tendsto (fun n => (F n t).entropy / n) atTop (𝓝 (f t).entropy) :=
  (Article.theorem_1_4 h sys info moment hT t ht).1

include hk in
example :
    Tendsto (fun n => ∫ x : Config k, |(F n t).marginal (f t) k x - (f t).tensor k x|)
      atTop (𝓝 0) :=
  (Article.theorem_1_4 h sys info moment hT t ht).2 k hk

omit ht in
example :
    TendstoUniformlyOn (fun n t => (F n t).entropy / n) (fun t => (f t).entropy)
      atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).entropy

omit ht in
include hk in
example :
    TendstoUniformlyOn (fun n t => wasserstein₂ ((F n t).marginal (f t) k) ((f t).tensor k))
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).wasserstein k hk

omit ht in
include hk in
example :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|) (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).strong k hk

omit ht in
include hk in
example (φ : Velocity → ℝ) (d : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      ((F n t).marginal (f t) k x - (f t).tensor k x) * ∏ i, φ (x i))
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.uniform h sys info moment hT).weak k hk φ d c

end

-- Public C_b² example from README.md
example {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (hi : FiniteFisher γ (f 0)) (hm : HighMoment γ (f 0)) (hp : 0 < T)
    (k : ℕ) (hk : 1 ≤ k) :
    TendstoUniformlyOn (fun n t => ∫ x : Config k,
      |(F n t).marginal (f t) k x - (f t).tensor k x|)
      (fun _ => 0) atTop (Icc 0 T) :=
  (Article.bounded_tests h hi hm hp sys).strong k hk
