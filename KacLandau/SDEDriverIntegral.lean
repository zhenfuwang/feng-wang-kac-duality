import KacLandau.SDEDriverPartition

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE.Driver


variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 m} {Y g : Ω → ℝ → ℝ} {C R : ℝ} {s t : ℝ≥0} {B : Set Ω}

structure Data (μ : Measure Ω) (ℱ : Filtration ℝ≥0 m) (Y g : Ω → ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  bound : ∀ q u, |Y q u| ≤ C
  cont : ∀ q, Continuous (Y q)
  adapted : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun q => Y q t)
  joint : Measurable (fun r : ℝ × Ω => Y r.2 r.1)
  drift : ∀ t : ℝ≥0, Integrable (fun r : ℝ × Ω => g r.2 r.1)
    ((volume.restrict (Ioc 0 (t:ℝ))).prod μ)
  mart : Martingale (fun (t : ℝ≥0) q => comp (Y q) (g q) t) ℱ μ

namespace Data
variable (D : Data μ ℱ Y g C)
include D

omit [IsFiniteMeasure μ] in
theorem prim_meas (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun q => prim (g q) t) := by
  simpa [comp,Pi.sub_def] using (D.adapted t).sub (D.mart.stronglyAdapted t)

theorem step_int (r : 0 ≤ R) {a b : ℝ} (pa : (s:ℝ) ≤ a)
    (l : a ≤ b) (hB : MeasurableSet[ℱ s] B) :
    Integrable (fun q => step R (Y q) (g q) a b) μ ∧
    (∫ q in B, step R (Y q) (g q) a b ∂μ) = 0 := by
  lift a to ℝ≥0 using s.coe_nonneg.trans pa
  lift b to ℝ≥0 using (s.coe_nonneg.trans pa).trans l
  let W (q : Ω) := 2 * clip R (prim (g q) a)
  let X (t : ℝ≥0) (q : Ω) := comp (Y q) (g q) t
  have w : StronglyMeasurable[ℱ a] W :=
    (show Continuous (fun u => 2 * clip R u) by unfold clip; fun_prop).comp_stronglyMeasurable
      (D.prim_meas a)
  have j (t : ℝ≥0) : Integrable (W * X t) μ := by
    refine (D.mart.integrable t).bdd_mul (w.mono (ℱ.le a)).aestronglyMeasurable
      (c := 2*R) (ae_of_all _ fun q => ?_)
    unfold W; rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (clip_le r _) (by norm_num)
  have eq : (fun q => step R (Y q) (g q) a b) = W * X a - W * X b := by
    ext q
    simp only [step,Pi.sub_apply,Pi.mul_apply,W,X,mul_sub]
  rw [show (fun q => step R (Y q) (g q) a b) = _ from eq]
  refine ⟨(j a).sub (j b),?_⟩
  change ∫ q in B, (W * X a - W * X b) q ∂μ = 0
  rw [integral_sub' (j a).integrableOn (j b).integrableOn,sub_eq_zero,
    ← setIntegral_condExp (ℱ.le a) (j b) (ℱ.mono (show s ≤ a from pa) _ hB)]
  apply integral_congr_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left w (j b) (D.mart.integrable b),
    D.mart.condExp_ae_eq (show a ≤ b from l)] with q e f
  exact (e.trans (congrArg (W q * ·) f)).symm

theorem approx_int (r : 0 ≤ R) (l : s ≤ t) (hB : MeasurableSet[ℱ s] B) (k : ℕ) :
    Integrable (fun q => approx s t R (Y q) (g q) k) μ ∧
    (∫ q in B, approx s t R (Y q) (g q) k ∂μ) = 0 := by
  have z (j : ℕ) := D.step_int r (node_ge (show (s:ℝ) ≤ t from l) k j)
    (node_le l k (Nat.le_succ j)) hB
  unfold approx
  exact ⟨integrable_finsetSum _ fun j _ => (z j).1,by
    erw [integral_finsetSum (range (k+1)) fun j _ => (z j).1.integrableOn]
    exact sum_eq_zero fun j _ => (z j).2⟩

theorem mass_int (t : ℝ≥0) : Integrable (fun q => mass (g q) t) μ :=
  (D.drift t).abs.integral_prod_right

theorem prod_int (t : ℝ≥0) : Integrable (fun q => prim (Y q * g q) t) μ :=
  ((D.drift t).bdd_mul D.joint.aestronglyMeasurable (c := C) (ae_of_all _ fun u =>
     by rw [Real.norm_eq_abs]; exact D.bound _ _)).integral_prod_right

theorem cross_int (r : 0 ≤ R) (t : ℝ≥0) :
    Integrable (fun q => 2 * Y q t * clip R (prim (g q) t)) μ := by
  have c := (show Continuous (clip R) by unfold clip; fun_prop).comp_stronglyMeasurable
    ((D.prim_meas t).mono (ℱ.le t))
  exact ((D.drift t).integral_prod_right.abs.mono' c.aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact clip_abs r _)).bdd_mul
    (aestronglyMeasurable_const.mul ((D.adapted t).mono (ℱ.le t)).aestronglyMeasurable)
    (c := 2*C) (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (D.bound _ _) (by norm_num))

theorem quad_int (r : 0 ≤ R) (t : ℝ≥0) :
    Integrable (fun q => quad R (prim (g q) t)) μ := by
  have c := (show Continuous (quad R) by unfold quad clip; fun_prop).comp_stronglyMeasurable
    ((D.prim_meas t).mono (ℱ.le t))
  refine ((D.drift t).integral_prod_right.abs.const_mul (2*R)).mono' c.aestronglyMeasurable
    (ae_of_all _ fun _ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (quad_nonneg r _)]
  exact quad_le r _

theorem corr_int (r : 0 ≤ R) (t : ℝ≥0) :
    Integrable (fun q => corr R (Y q) (g q) t) μ :=
  ((D.quad_int r t).sub (D.cross_int r t)).add ((D.prod_int t).const_mul 2)

theorem rest_int (t : ℝ≥0) (R : ℝ) : Integrable (fun q => rest C R (g q) t) μ := by
  have j := D.mass_int t
  have h : AEStronglyMeasurable (fun q => rest C R (g q) t) μ :=
    (show Measurable (fun x : ℝ => (if x ≤ R then 0 else 4*C) * x) by
      exact (Measurable.ite measurableSet_Iic measurable_const measurable_const).mul
        measurable_id).comp_aemeasurable j.aemeasurable |>.aestronglyMeasurable
  refine (j.const_mul (4*C)).mono' h (ae_of_all _ fun q => ?_)
  have p := D.pos
  have m := mass_nn (g q) t
  rw [Real.norm_eq_abs,rest]
  split
  · rw [zero_mul,abs_zero]; positivity
  · rw [abs_of_nonneg (by positivity)]

end Data
end KacLandau.SDE.Driver
end
