import KacLandau.Consistency

/-! # First and second angular velocities -/

noncomputable section
open MeasureTheory Real
namespace KacLandau

theorem turn_deriv (a b : Axis) (z : Velocity) (s : ℝ) :
    HasDerivAt (fun t => turn a b t z) (spin a b (turn a b s z)) s := by
  have d := (((Real.hasDerivAt_sin s).smul_const (spin a b z)).const_add z).add
    (((Real.hasDerivAt_cos s).const_sub 1).smul_const (spin a b (spin a b z)))
  refine d.congr_deriv ?_
  simp only [turn,spin_add,spin_smul,spin_three,neg_neg]
  module

def spinCLM (a b : Axis) : Velocity →L[ℝ] Velocity :=
  LinearMap.toContinuousLinearMap {
    toFun := spin a b
    map_add' := spin_add a b
    map_smul' := fun r v => spin_smul a b v r }

@[fun_prop] theorem spin_cont (a b : Axis) : Continuous (spin a b) := (spinCLM a b).continuous

variable {n : ℕ} (l : Label n) (x : Config n) (s : ℝ)

def firstV (l : Label n) (x : Config n) :=
  kick l.1 l.2.1 ((1/2:ℝ) • spin l.2.2.1 l.2.2.2 (rel l x))

def secondV (l : Label n) (x : Config n) :=
  kick l.1 l.2.1 ((1/2:ℝ) • spin l.2.2.1 l.2.2.2 (spin l.2.2.1 l.2.2.2 (rel l x)))

theorem rel_hit : rel l (hit l s x) = turn l.2.2.1 l.2.2.2 s (rel l x) :=
  relative _ _ _ _ _ _

@[simp] theorem norm_rel_hit : ‖rel l (hit l s x)‖ = ‖rel l x‖ := by rw [rel_hit,norm_turn]
@[simp] theorem scale_hit_energy : energy (hit l s x) = energy x := collide_energy _ _ _ _ _ _

theorem hit_deriv : HasDerivAt (fun t => hit l t x) (firstV l (hit l s x)) s := by
  rw [firstV,rel_hit]
  exact ((kick l.1 l.2.1).hasFDerivAt.comp_hasDerivAt s
    (((turn_deriv _ _ (rel l x) s).sub_const (rel l x)).const_smul (1/2:ℝ))).const_add x

theorem firstV_deriv : HasDerivAt (fun t => firstV l (hit l t x)) (secondV l (hit l s x)) s := by
  simp only [firstV,secondV,rel_hit]
  exact (kick l.1 l.2.1).hasFDerivAt.comp_hasDerivAt s
    (((spinCLM _ _).hasFDerivAt.comp_hasDerivAt s
      (turn_deriv _ _ (rel l x) s)).const_smul (1/2:ℝ))

theorem half_norm (u : Velocity) : ‖(1/2:ℝ) • u‖ ≤ ‖u‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem firstV_norm : ‖firstV l x‖ ≤ ‖rel l x‖ :=
  (kick_norm _ _ _).trans ((half_norm _).trans (spin_norm _ _ _))

theorem secondV_norm : ‖secondV l x‖ ≤ ‖rel l x‖ :=
  (kick_norm _ _ _).trans ((half_norm _).trans
    ((spin_norm _ _ _).trans (spin_norm _ _ _)))

@[fun_prop] theorem rel_cont : Continuous (rel l) := by unfold rel; fun_prop
@[fun_prop] theorem firstV_cont : Continuous (firstV l) := by unfold firstV; fun_prop
@[fun_prop] theorem secondV_cont : Continuous (secondV l) := by unfold secondV; fun_prop

@[fun_prop] theorem hit_cont : Continuous (fun t => hit l t x) :=
  continuous_iff_continuousAt.mpr fun t => (hit_deriv l x t).continuousAt

end KacLandau
end
