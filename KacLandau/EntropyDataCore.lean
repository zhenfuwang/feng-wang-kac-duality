import KacLandau.EntropyBalanceConstruction

/-!
# Weighted smooth cores for the initial density

Approximate the density multiplied by one plus kinetic energy in L¹.
Divide out the smooth positive weight before applying the bounded scalar
truncation. The error from the truncation is small in the same norm.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix

variable {M : ℝ} {P : PDF Velocity}

theorem size_integral (i : Integrable kinetic P.prob) :
    Integrable (fun x => P x * size x) :=
  P.expect_int.mp (show Integrable size P.prob from (integrable_const _).add i)

theorem gaussian_size_integral : Integrable (fun x => Equilibrium.law x * size x) := by
  simpa only [Equilibrium.law,mul_assoc] using
    (Equilibrium.rapid.mul_growth growth_size).integrable.const_mul Equilibrium.mass⁻¹

theorem weighted_floor (i : Integrable kinetic P.prob) :
    Tendsto (fun j => ∫ x, min (P x) (shrink j) * size x) atTop (𝓝 0) := by
  rw [← integral_zero Velocity ℝ]
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    ((P.meas.min measurable_const).mul size_cont.measurable).aestronglyMeasurable)
    (size_integral i) (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg
      (le_min (P.nonneg x) (shrink_pos j).le) (size_pos x).le)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (size_pos x).le
  simpa only [min_eq_right (P.nonneg x),zero_mul] using
    ((tendsto_const_nhds (x := P x)).min shrink_lim).mul_const (size x)

theorem weighted_core (i : Integrable kinetic P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M)
    {ε : ℝ} (p : 0 < ε) :
    ∃ g : Velocity → ℝ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      (∀ x, g x ∈ Icc 0 (2*M+1)) ∧
      Integrable (fun x => |P x - g x| * size x) ∧ (∫ x, |P x - g x| * size x) ≤ ε := by
  obtain ⟨f,k,d,a⟩ := lOne_approx (size_integral i) (half_pos p)
  obtain ⟨j,r⟩ := ((weighted_floor i).eventually (gt_mem_nhds (half_pos p))).exists
  let u (x : Velocity) := f x / size x
  have ku : HasCompactSupport u := HasCompactSupport.intro k.isCompact
    (fun x hx => by simp [u,image_eq_zero_of_notMem_tsupport hx])
  have ds : ContDiff ℝ ∞ size := contDiff_const.add (contDiff_id.norm_sq ℝ)
  have du : ContDiff ℝ ∞ u := d.div ds (fun x => (size_pos x).ne')
  let g (x : Velocity) := truncateValue M (shrink j) (u x)
  have kg : HasCompactSupport g := ku.mul_right.mul_right
  have dg : ContDiff ℝ ∞ g := by unfold g truncateValue; fun_prop
  have h : Integrable (fun x => min (P x) (shrink j) * size x) := by
    apply (size_integral i).mono_nonneg
      ((P.meas.min measurable_const).mul size_cont.measurable).aestronglyMeasurable
    · exact ae_of_all _ fun x => mul_nonneg
        (le_min (P.nonneg x) (shrink_pos j).le) (size_pos x).le
    exact ae_of_all _ fun x => mul_le_mul_of_nonneg_right (min_le_left _ _) (size_pos x).le
  have w := ((size_integral i).sub (d.continuous.integrable_of_hasCompactSupport k)).abs
  have e : ∀ᵐ x, |P x - g x| * size x ≤
      |P x * size x - f x| + min (P x) (shrink j) * size x := by
    filter_upwards [b] with x hx
    have z := mul_le_mul_of_nonneg_right (truncate_error (shrink_pos j)
      ⟨P.nonneg x,hx⟩ (u x)) (size_pos x).le
    rw [add_mul] at z
    refine z.trans_eq ?_
    congr 1
    rw [← abs_of_pos (size_pos x),← abs_mul,sub_mul]
    unfold u
    rw [div_mul_cancel₀ _ (size_pos x).ne',abs_of_pos (size_pos x)]
  have l : Integrable (fun x => |P x - g x| * size x) := (w.add h).mono_nonneg
    (((P.int.sub (dg.continuous.integrable_of_hasCompactSupport kg)).abs).1.mul size_cont.aestronglyMeasurable)
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (size_pos x).le) e
  refine ⟨g,kg,dg,fun x => (truncate_bounds m (shrink_pos j) (u x)).1,l,?_⟩
  refine (integral_mono_ae l (w.add h) e).trans ?_
  rw [integral_add' w h]
  exact (add_le_add a r.le).trans_eq (add_halves ε)

end KacLandau.Appendix
end
