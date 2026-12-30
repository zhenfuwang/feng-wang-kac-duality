import KacLandau.HardInitialScore
import KacLandau.HardAngularBasic

/-! # An exchangeable product that detects the inner face of the cutoff -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

private def packet (w : Velocity) : ContDiffBump w :=
  ⟨1/16,1/8,by norm_num,by norm_num⟩

private def packets (v : Velocity) :=
  packet 0 v + (packet (basis 0) v + packet (-basis 0) v)

private theorem packets_even (v : Velocity) : packets (-v) = packets v := by
  have e (w : Velocity) : packet w (-v) = packet (-w) v := by
    rw [ContDiffBump.apply,ContDiffBump.apply,show -v - w = -(v - -w) by abel,
      smul_neg,ContDiffBumpBase.symmetric]
    rfl
  unfold packets
  rw [e,e,e,neg_zero,neg_neg,add_comm (packet (-basis 0) v)]

private theorem packets_smooth : ContDiff ℝ ∞ packets :=
  (packet _).contDiff.add ((packet _).contDiff.add (packet _).contDiff)

private theorem packets_compact : HasCompactSupport packets :=
  (packet _).hasCompactSupport.add ((packet _).hasCompactSupport.add (packet _).hasCompactSupport)

private theorem packets_pos : 0 < packets 0 ∧ 0 < packets (basis 0) := by
  have e (v) : packet v v = 1 :=
    (packet v).one_of_mem_closedBall (Metric.mem_closedBall_self (packet v).rIn_pos.le)
  unfold packets
  rw [e,e]
  exact ⟨add_pos_of_pos_of_nonneg one_pos (add_nonneg (packet _).nonneg (packet _).nonneg),
    add_pos_of_nonneg_of_pos (packet _).nonneg (add_pos_of_pos_of_nonneg one_pos (packet _).nonneg)⟩

private theorem packet_transverse {v : Velocity} (p : packets v ≠ 0)
    {j : Axis} (h : j ≠ 0) : |v j| ≤ 1/8 := by
  by_contra! b
  have out (w : Velocity) (e : w j = 0) : packet w v = 0 := by
    apply (packet w).zero_of_le_dist
    rw [dist_eq_norm]
    have u := axis_bound (v-w) j
    simp only [PiLp.sub_apply,e,sub_zero] at u
    exact b.le.trans u
  exact p (by rw [packets,out 0 rfl,out (basis 0) (by simp [h]),
    out (-basis 0) (by simp [h]),zero_add,zero_add])

private theorem transverse_sq (x : Config 2) (p : packets (x 0) ≠ 0)
    (q : packets (x 1) ≠ 0) {j : Axis} (h : j ≠ 0) : (z x j)^2 ≤ 1/16 := by
  have r := (abs_sub _ _).trans (add_le_add (packet_transverse p h) (packet_transverse q h))
  change |z x j| ≤ _ at r
  nlinarith [sq_abs (z x j),abs_nonneg (z x j)]

private theorem packets_sign (x : Config 2) (p : packets (x 0) ≠ 0)
    (q : packets (x 1) ≠ 0) (h : 1/2 ≤ s x) : 0 ≤ A x := by
  have r : s x = (z x 0)^2 + (z x 1)^2 + (z x 2)^2 := by
    simp [s,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs]
  unfold A
  linarith [transverse_sq x p q (j := 1) (by decide),transverse_sq x p q (j := 2) (by decide)]

private theorem square_pdf {f : Velocity → ℝ} (df : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (ev : ∀ v, f (-v) = f v) (p : 0 < f 0) :
    ∃ P : PDF Velocity, ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧
    (∀ v, P (-v) = P v) ∧ (∀ γ, FiniteFisher γ P) ∧ ∀ v, 0 < P v ↔ f v ≠ 0 := by
  let m := ∫ v, f v ^ 2
  have sqk : HasCompactSupport (fun v => f v ^ 2) :=
    cf.comp_left (g := fun a : ℝ => a^2) (by simp)
  have i : Integrable (fun v => f v ^ 2) :=
    (df.continuous.pow 2).integrable_of_hasCompactSupport sqk
  have b : 0 < m := integral_pos_of_integrable_nonneg_nonzero
    (df.continuous.pow 2) i (fun v => sq_nonneg _) (pow_ne_zero 2 p.ne')
  let B (v) := f v / Real.sqrt m
  have d : ContDiff ℝ ∞ B := df.div_const _
  have k : HasCompactSupport B := cf.comp_left (g := fun a => a / Real.sqrt m) (by simp)
  have l : HasCompactSupport (fun v => B v ^ 2) :=
    k.comp_left (g := fun a : ℝ => a^2) (by simp)
  have mass : (∫ v, B v ^ 2) = 1 := by
    simp only [B,div_pow,Real.sq_sqrt b.le]
    rw [integral_div]
    exact div_self b.ne'
  let P : PDF Velocity := ⟨fun v => B v ^ 2,(d.pow 2).continuous.measurable,fun _ => sq_nonneg _,
    (d.pow 2).continuous.integrable_of_hasCompactSupport l,mass⟩
  refine ⟨P,d.pow 2,l,?_,square_cost (d.of_le (by simp)) k rfl,?_⟩
  · intro v
    change (f (-v) / Real.sqrt m)^2 = (f v / Real.sqrt m)^2
    rw [ev]
  intro v
  change 0 < (f v / Real.sqrt m)^2 ↔ _
  rw [sq_pos_iff]
  exact ⟨fun x h => x (by rw [h,zero_div]),fun x => div_ne_zero x (Real.sqrt_pos.mpr b).ne'⟩

/-- Three packets placed symmetrically on the first axis. The transverse support is narrow enough
that the quadrupole is nonnegative on the part of the law near unit separation. -/
theorem packet_law : ∃ P : PDF Velocity, ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧
    (∀ v, P (-v) = P v) ∧ (∀ γ, FiniteFisher γ P) ∧ 0 < P 0 ∧ 0 < P (basis 0) ∧
    ∀ x : Config 2, 1/2 ≤ s x → 0 ≤ P.tensor 2 x * A x := by
  obtain ⟨P,d,k,ev,f,pos⟩ := square_pdf packets_smooth packets_compact packets_even packets_pos.1
  refine ⟨P,d,k,ev,f,(pos _).mpr packets_pos.1.ne',(pos _).mpr packets_pos.2.ne',?_⟩
  intro x h
  by_cases p : packets (x 0) = 0
  · have a := le_antisymm ((not_lt.mp (fun v => (pos (x 0)).mp v p))) (P.nonneg _)
    simp [PDF.tensor_apply,Fin.prod_univ_two,a]
  by_cases q : packets (x 1) = 0
  · have a := le_antisymm ((not_lt.mp (fun v => (pos (x 1)).mp v q))) (P.nonneg _)
    simp [PDF.tensor_apply,Fin.prod_univ_two,a]
  exact mul_nonneg ((P.tensor 2).nonneg _) (packets_sign _ p q h)

end KacLandau.Hard
end
