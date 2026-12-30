import KacLandau.JointFullHeatMass

/-! # Monotonicity for viscous trajectories without any growth condition on the score -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

namespace Trajectory
variable {s : ℝ}
variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}
variable (a : Trajectory γ ε χ T F)
include a

theorem localized (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (e : s ≤ t) (m : ℕ) :
    (∫ x, cutoff m x * density (F t) x) - (∫ x, cutoff m x * density (F s) x) ≤
      ∫ r in Ioc s t, ∫ x, regularized γ ε χ n (cutoff m) x * density (F r) x := by
  refine duhamel a.fisher_cont a.prod_cont (fun r hr x =>
    density_derivative (a.smooth r (Ioc_subset_Icc_self hr)) (a.pos r (Ioc_subset_Icc_self hr))
      (a.pde.equation r hr x) (a.differentiate r hr x))
      (cutoff_smooth m).continuous (cutoff_compact m)
      (boundary_cont a.fisher_cont m) ?_ hs ht e
  intro r hr
  have u := Ioc_subset_Icc_self hr
  have w (i j : Fin n) : Weight i j (cutoff m) :=
    ⟨one (cutoff_smooth m),cutoff_compact m,fun _ => shellCut_nn _ _,
      fun a b t x => cutoff_hit m (i,j,a,b) x t⟩
  refine (local_regularized a.freq (a.smooth r u) (a.pos r u) (a.even r u)
    a.heat_pos.le w (cutoff_compact m) (cutoff_smooth m) (fun _ => shellCut_nn _ _)).trans_eq ?_
  rw [fisher_eq (a.smooth r u) (a.pos r u),cutoff_generator,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem remainder (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Tendsto (fun m => ∫ r in Ioc s t, ∫ x,
      regularized γ ε χ n (cutoff m) x * density (F r) x) atTop (𝓝 0) := by
  let μ : Measure (ℝ × Config n) := (volume.restrict (Ioc s t)).prod volume
  have u : μ ≤ Entropy.cylinder n t :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hs.1 le_rfl) le_rfl) le_rfl
  have j := (a.spacetime ht).mono_measure u
  obtain ⟨C,c⟩ := (laplacian_compact (shellCut_support (n := n) 0)).exists_bound_of_continuous
    (laplacian_cont (shellCut_smooth 0))
  let B (m : ℕ) := ‖ε‖ * (radius m ^ 2 * C)
  have r : Tendsto (fun m => B m * ∫ z, ‖density (F z.1) z.2‖ ∂μ) atTop (𝓝 0) := by
    simpa [B] using ((((radius_lim.pow 2).mul_const C).const_mul ‖ε‖).mul_const
      (∫ z, ‖density (F z.1) z.2‖ ∂μ))
  refine squeeze_zero_norm (fun m => ?_) r
  have k : Integrable (fun z => regularized γ ε χ n (cutoff m) z.2 * density (F z.1) z.2) μ := by
    rw [cutoff_generator]
    exact (compact_int ht a.fisher_cont ((laplacian_cont (cutoff_smooth m)).const_mul ε)
      (laplacian_compact (cutoff_compact m)).mul_left).mono_measure u
  rw [← integral_prod _ k,← integral_const_mul]
  apply norm_integral_le_of_norm_le (j.norm.const_mul _)
  refine ae_of_all _ fun z => ?_
  rw [norm_mul,regularized_cutoff,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c _) (sq_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

theorem cut_int (ht : t ∈ Icc 0 T) (m : ℕ) :
    Integrable (fun x => cutoff m x * density (F t) x) :=
  ((cutoff_smooth m).continuous.mul (slice a.fisher_cont ht)).integrable_of_hasCompactSupport
    (cutoff_compact m).mul_right

theorem cut_eq (ht : t ∈ Icc 0 T) (m : ℕ) :
    (∫⁻ x, ENNReal.ofReal (cutoff m x * density (F t) x)) =
      ENNReal.ofReal (∫ x, cutoff m x * density (F t) x) :=
  (ofReal_integral_eq_lintegral_ofReal (a.cut_int ht m) (ae_of_all _ fun x =>
    mul_nonneg (shellCut_nn _ _) (density_nn _ x))).symm

/-- Fisher monotonicity up to the initial slice, allowing infinite initial information. -/
theorem antitone : AntitoneOn (fun r => (F r).jointFisher) (Icc 0 T) := by
  intro s hs t ht e
  change (F t).jointFisher ≤ (F s).jointFisher
  rw [PDF.jointFisher_eq_lintegral ((a.smooth t ht).of_le (by decide))]
  let G (m : ℕ) (x : Config n) := ENNReal.ofReal (cutoff m x * density (F t) x)
  have b (m) : AEMeasurable (G m) volume := (a.cut_int ht m).aemeasurable.ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) b).trans
    (liminf_le_of_le (h := ?_)))
  · refine lintegral_mono fun x => le_of_eq ?_
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (cutoff_limit x _)).liminf_eq).symm
  intro r y
  have j := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (a.remainder hs ht)).add_const (F s).jointFisher
  rw [ENNReal.ofReal_zero,zero_add] at j
  refine ge_of_tendsto j ?_
  filter_upwards [y] with m hm
  refine hm.trans ?_
  unfold G
  rw [a.cut_eq ht m]
  refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
    (a.localized hs ht e m))).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [← a.cut_eq hs m,PDF.jointFisher_eq_lintegral ((a.smooth s hs).of_le (by decide))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (density_nn _ _) (shellCut_le _ _))

end Trajectory
end KacLandau.JointFisher.Angular.Full
end
