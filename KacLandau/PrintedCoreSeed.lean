import KacLandau.PrintedCoreConvolution

/-! # Three narrow packets on the first coordinate axis -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

structure Seed (P : PDF Velocity) : Prop where
  smooth : ContDiff ℝ ∞ P.val
  compact : HasCompactSupport P.val
  even : ∀ v, P (-v) = P v
  center : 0 < P 0
  side : 0 < P (basis 0)
  size : ∀ v, P v ≠ 0 → ‖v‖ ≤ 3/2 ∧ ∀ j : Axis, j ≠ 0 → |v j| ≤ 1/64

variable {η P : PDF Velocity} {C : ℝ}

theorem seed_exists (k : Kernel η C) : ∃ P, Seed P := by
  let F (v : Velocity) := (η v + η (v - basis 0) + η (v - -basis 0)) / 3
  have a (u : Velocity) : ContDiff ℝ ∞ (fun v => η (v-u)) :=
    k.smooth.comp (contDiff_id.sub contDiff_const)
  have b (u : Velocity) : HasCompactSupport (fun v => η (v-u)) :=
    k.compact.comp_homeomorph (Homeomorph.subRight u)
  have j (u : Velocity) := (a u).continuous.integrable_of_hasCompactSupport (μ := volume) (b u)
  have d : ContDiff ℝ ∞ F :=
    ((k.smooth.add (a _)).add (a _)).div_const _
  have l : HasCompactSupport F :=
    ((k.compact.add (b (basis 0))).add (b (-basis 0))).comp_left (g := fun r => r / 3) (by simp)
  have m : (∫ v, F v) = 1 := by
    unfold F
    rw [integral_div,integral_add (η.int.fun_add (j _)) (j _),integral_add η.int (j _),
      integral_sub_right_eq_self,integral_sub_right_eq_self,η.mass]
    norm_num
  let Q : PDF Velocity :=
    ⟨F,d.continuous.measurable,fun _ => div_nonneg
      (add_nonneg (add_nonneg (η.nonneg _) (η.nonneg _)) (η.nonneg _)) (by norm_num),
      d.continuous.integrable_of_hasCompactSupport l,m⟩
  refine ⟨Q,d,l,?_,?_,?_,?_⟩
  · intro v
    have r (w : Velocity) : η (-v-w) = η (v- -w) :=
      k.radial _ _ (by rw [show -v-w = -(v- -w) by abel,norm_neg])
    change F (-v) = F v
    unfold F
    rw [k.radial (-v) v (norm_neg _),r,r,neg_neg,add_right_comm]
  · exact div_pos (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg k.pos (η.nonneg _)) (η.nonneg _)) (by norm_num)
  · have u : 0 < η (basis 0 - basis 0) := by rw [sub_self]; exact k.pos
    exact div_pos (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (η.nonneg _) u) (η.nonneg _)) (by norm_num)
  intro v nz
  have w : ∃ u : Velocity, ‖u‖ ≤ 1 ∧ (∀ j : Axis, j ≠ 0 → u j = 0) ∧ η (v-u) ≠ 0 := by
    by_cases i : η v = 0
    · by_cases r : η (v-basis 0) = 0
      · refine ⟨-basis 0,by simp,fun j h => by simp [h],fun s => nz ?_⟩
        change F v = 0
        simp only [F,i,r,s,zero_add,zero_div]
      exact ⟨basis 0,by simp,fun j h => by simp [h],r⟩
    exact ⟨0,by simp,fun _ _ => rfl,by simpa using i⟩
  obtain ⟨u,r,s,t⟩ := w
  constructor
  · linarith [k.small _ t,norm_sub_norm_le v u]
  intro i h
  have y := axis_bound (v-u) i
  simp only [PiLp.sub_apply,s i h,sub_zero] at y
  exact y.trans (k.small _ t).le

theorem conv_pos (k : Kernel η C) (d : Seed P) {x} (p : 0 < P x) : 0 < conv P η x := by
  have c : Continuous (fun y => P y * η (x-y)) :=
    d.smooth.continuous.mul (k.smooth.continuous.comp (continuous_const.sub continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero c
    (c.integrable_of_hasCompactSupport d.compact.mul_right)
    (fun _ => mul_nonneg (P.nonneg _) (η.nonneg _))
    (mul_pos p (show 0 < η (x-x) by rw [sub_self]; exact k.pos)).ne'

theorem conv_size (k : Kernel η C) (d : Seed P) {x} (p : conv P η x ≠ 0) :
    ‖x‖ ≤ 2 ∧ ∀ j : Axis, j ≠ 0 → |x j| ≤ 1/32 := by
  have e : ∃ y, P y ≠ 0 ∧ η (x-y) ≠ 0 := by
    by_contra! z
    apply p
    change (∫ y, P y * η (x-y)) = 0
    exact (integral_eq_zero_of_ae (ae_of_all _ fun y => by
      by_cases b : P y = 0
      · simp [b]
      simp [z y b]))
  obtain ⟨y,u,w⟩ := e
  obtain ⟨a,b⟩ := d.size _ u
  have r := k.small _ w
  constructor
  · linarith [norm_sub_norm_le x y]
  intro j h
  have g := (axis_bound (x-y) j).trans r.le
  simp only [PiLp.sub_apply] at g
  linarith [abs_sub_abs_le_abs_sub (x j) (y j),b j h]

end KacLandau.Appendix.Printed.Core
end
