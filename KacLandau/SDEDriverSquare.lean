import KacLandau.SDEDriverIntegral
import KacLandau.Moment

/-!
# A conditional square identity with integrable drift density

The drift need only be integrable in space and time. First pass to the
limit in the predictable sums at fixed truncation. Fatou then gives the
second moment of the primitive. The truncation can now be removed.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE.Driver

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 m} {Y g : Ω → ℝ → ℝ} {C R : ℝ} {s t : ℝ≥0} {B : Set Ω}

theorem rest_norm (c : 0 ≤ C) (g : ℝ → ℝ) (t R : ℝ) :
    ‖rest C R g t‖ ≤ 4*C*mass g t := by
  have p := mass_nn g t
  rw [Real.norm_eq_abs,rest]
  split
  · rw [zero_mul,abs_zero]; positivity
  · rw [abs_of_nonneg (by positivity)]

namespace Data
variable (D : Data μ ℱ Y g C)
include D

theorem clipped_identity (r : 0 ≤ R) (l : s ≤ t) (hB : MeasurableSet[ℱ s] B) :
    |(∫ q in B, corr R (Y q) (g q) t ∂μ) - ∫ q in B, corr R (Y q) (g q) s ∂μ| ≤
      ∫ q in B, rest C R (g q) t ∂μ := by
  let J (k : ℕ) (q : Ω) := defect s t C R (Y q) (g q) k
  have a := D.corr_int r t
  have b := D.corr_int r s
  have d := D.rest_int t R
  have e := D.approx_int r l hB
  have j (k : ℕ) : Integrable (J k) μ := by
    have z := (((a.sub b).sub (e k).1).abs.sub d)
    exact (integrable_zero _ _ _).sup z
  have v : Tendsto (fun k => ∫ q in B, J k q ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.restrict B) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      (j k).aestronglyMeasurable.restrict)
      ((D.mass_int t).const_mul (4 * (2 * (C + R)))).integrableOn ?_ ?_
    · intro k
      apply ae_restrict_of_ae
      filter_upwards [(D.drift t).prod_left_ae] with q i
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ J k q from le_max_left _ _)]
      exact defect_le i (D.cont q) (D.bound q) s.coe_nonneg l r k
    · apply ae_restrict_of_ae
      filter_upwards [(D.drift t).prod_left_ae] with q i
      exact defect_lim i (D.cont q) (D.bound q) s.coe_nonneg l r
  have z := v.add_const (∫ q in B, rest C R (g q) t ∂μ)
  rw [zero_add] at z
  apply ge_of_tendsto' z
  intro k
  rw [← integral_add (j k).integrableOn d.integrableOn,
    ← integral_sub a.integrableOn b.integrableOn]
  refine le_trans (b := |∫ q in B, corr R (Y q) (g q) t - corr R (Y q) (g q) s -
    approx s t R (Y q) (g q) k ∂μ|) ?_ ?_
  · erw [integral_sub (a.sub b).integrableOn (e k).1.integrableOn,(e k).2,sub_zero]
    exact le_rfl
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((a.sub b).sub (e k).1).abs.integrableOn) ((j k).add d).integrableOn ?_)
  intro q
  exact sub_le_iff_le_add.mp (le_max_right _ _)

theorem quad_mean (r : 0 ≤ R) (t : ℝ≥0) :
    (∫ q, quad R (prim (g q) t) ∂μ) ≤ 8 * C * ∫ q, mass (g q) t ∂μ := by
  have h := D.clipped_identity r (show 0 ≤ t from zero_le) MeasurableSet.univ
  have z (q : Ω) : corr R (Y q) (g q) 0 = 0 := by
    simp [corr,quad,prim,clip_eq (show |(0:ℝ)| ≤ R from by simpa using r)]
  simp only [NNReal.coe_zero,z,setIntegral_univ,integral_zero,sub_zero] at h
  have a := D.corr_int r t
  have b := D.rest_int t R
  have m := D.mass_int t
  have e : (∫ q, quad R (prim (g q) t) ∂μ) ≤ ∫ q, corr R (Y q) (g q) t +
      4*C*mass (g q) t ∂μ := by
    refine integral_mono_ae (D.quad_int r t) (a.add (m.const_mul _)) ?_
    filter_upwards [(D.drift t).prod_left_ae] with q i
    have u : |prim (Y q * g q) t| ≤ C * mass (g q) t := by
      unfold mass prim
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono
        (mul_int i (D.cont q) (D.bound q)).abs (i.abs.const_mul _) ?_)
      intro x
      simp only [Pi.mul_apply,abs_mul]
      exact mul_le_mul_of_nonneg_right (D.bound _ _) (abs_nonneg _)
    have f := mul_le_mul (D.bound q t) ((clip_abs r (prim (g q) t)).trans (prim_le _ _))
      (abs_nonneg _) D.pos
    rw [← abs_mul] at f
    change quad R (prim (g q) t) ≤ corr R (Y q) (g q) t + _
    unfold corr
    linarith only [abs_le.mp u,abs_le.mp f]
  have w := integral_mono b (m.const_mul (4*C)) (fun q =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using rest_norm D.pos (g q) t R))
  rw [integral_add a (m.const_mul _),integral_const_mul] at e
  rw [integral_const_mul] at w
  linarith only [e,w,le_abs_self (∫ q, corr R (Y q) (g q) t ∂μ),h]

theorem prim_sq (t : ℝ≥0) : Integrable (fun q => prim (g q) t ^ 2) μ := by
  refine (integral_limit_bound (u := fun n q => quad n (prim (g q) t)) ?_
    (fun n => D.quad_int (Nat.cast_nonneg n) t)
    (fun n => ae_of_all _ fun q => quad_nonneg (Nat.cast_nonneg n) _)
    (fun n => D.quad_mean (Nat.cast_nonneg n) t)).1
  refine ae_of_all _ fun q => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    |prim (g q) t|)] with n hn
  rw [quad,clip_eq hn]
  ring

theorem comp_sq (t : ℝ≥0) : Integrable (fun q => comp (Y q) (g q) t ^ 2) μ := by
  have a := D.mart.integrable t
  refine ((integrable_const (μ := μ) (2*C^2)).add ((D.prim_sq t).const_mul 2)).mono'
    (a.aestronglyMeasurable.pow 2) (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (Y q t - prim (g q) t)^2 ≤ 2*C^2 + 2*prim (g q) t ^ 2
  have k := pow_le_pow_left₀ (abs_nonneg _) (D.bound q t) 2
  rw [sq_abs] at k
  nlinarith [sq_nonneg (Y q t + prim (g q) t)]

theorem corr_limit (B : Set Ω) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ q in B, corr n (Y q) (g q) t ∂μ) atTop
    (𝓝 (∫ q in B, comp (Y q) (g q) t ^ 2 - Y q t ^ 2 + 2 * prim (Y q * g q) t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (D.corr_int (Nat.cast_nonneg n) t).aestronglyMeasurable.restrict)
    (((D.prim_sq t).add ((D.mass_int t).const_mul (2*C))).add
      ((D.prod_int t).abs.const_mul 2)).integrableOn ?_ ?_
  · intro n
    refine ae_of_all _ fun q => ?_
    rw [Real.norm_eq_abs,corr]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_of_nonneg (quad_nonneg (Nat.cast_nonneg _) _)]
      exact quad_sq _ _
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.bound _ _) (by norm_num))
        ((clip_abs (Nat.cast_nonneg _) _).trans (prim_le _ _))
        (abs_nonneg _) (mul_nonneg (by norm_num) D.pos)
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  · refine ae_of_all _ fun q => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      |prim (g q) t|)] with n hn
    rw [corr,quad,clip_eq hn,comp]
    ring

theorem correction (l : s ≤ t) (hB : MeasurableSet[ℱ s] B) :
    (∫ q in B, comp (Y q) (g q) t ^ 2 - Y q t ^ 2 + 2 * prim (Y q * g q) t ∂μ) =
     ∫ q in B, comp (Y q) (g q) s ^ 2 - Y q s ^ 2 + 2 * prim (Y q * g q) s ∂μ := by
  have e : Tendsto (fun n : ℕ => ∫ q in B, rest C n (g q) t ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.restrict B) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (D.rest_int t n).aestronglyMeasurable.restrict)
      ((D.mass_int t).const_mul (4*C)).integrableOn
      (fun _ => ae_of_all _ fun q => rest_norm D.pos (g q) t _) ?_
    refine ae_of_all _ fun q => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (mass (g q) t))] with n hn
    simp [rest,hn]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_tendsto_of_tendsto' ((D.corr_limit B t).sub (D.corr_limit B s)).abs e
    fun n => D.clipped_identity (Nat.cast_nonneg n) l hB

end Data
end KacLandau.SDE.Driver
end
