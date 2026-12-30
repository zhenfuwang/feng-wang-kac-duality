import KacLandau.JointFullGapDeriv

/-! # Half turns and the antipodal map in a pair of relative velocities -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def Triple (a b c : Axis) : Prop := a ≠ b ∧ b ≠ c ∧ c ≠ a

theorem Triple.rotate (t : Triple a b c) : Triple b c a := ⟨t.2.1,t.2.2,t.1⟩

theorem Triple.expand (t : Triple a b c) (v : Velocity) :
    v a • basis a + v b • basis b + v c • basis c = v := by
  apply PiLp.ext
  intro d
  have h : d = a ∨ d = b ∨ d = c := by unfold Triple at t; unfold Axis at *; omega
  rcases h with e|e|e <;> subst d <;>
    simp [t.1,t.1.symm,t.2.1,t.2.1.symm,t.2.2,t.2.2.symm]

def R (i j : Fin n) (a : Axis) : Config n →L[ℝ] Config n :=
  ContinuousLinearMap.id ℝ _ + (kick i j).comp
    (((Z i j a).smulRight (basis a)) - L i j)

theorem R_apply (i j : Fin n) (a : Axis) (x : Config n) :
    R i j a x = x + kick i j (z i j x a • basis a - z i j x) := rfl

theorem R_half (i j : Fin n) (t : Triple a b c) :
    R i j a = collide i j b c Real.pi := by
  funext x
  rw [R_apply,collide]
  congr 2
  change _ = push b c Real.pi (z i j x)
  have u (v : Velocity) : spin b c (spin b c v) = v a • basis a - v := by
    simp only [spin,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,basis_apply]
    simp [t.2.1,t.2.1.symm]
    linear_combination (norm := module) -t.expand v
  simp [push,turn,u]
  module

theorem z_kick (r : i ≠ j) (v : Velocity) :
    z i j (kick i j v) = 2 • v := by
  rw [z,kick_left _ _ _ r,kick_right _ _ _ r,two_smul]
  abel

theorem zR (r : i ≠ j) (a : Axis) (x : Config n) :
    z i j (R i j a x) = (2 * z i j x a) • basis a - z i j x := by
  rw [R_apply,← L_apply,map_add,L_apply,L_apply,z_kick r]
  module

theorem R_R (r : i ≠ j) (a : Axis) (x : Config n) :
    R i j a (R i j a x) = x := by
  rw [R_apply,zR r,R_apply,add_assoc,← map_add]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,basis_apply,ite_true]
  rw [show ∀ v : Velocity, (v a • basis a - v) +
    ((2 * v a * 1 - v a) • basis a - ((2 * v a) • basis a - v)) = 0 from fun v => by module]
  simp

theorem R_other (r : i ≠ j) (t : Triple a b c) (x : Config n) :
    R i j a (R i j b x) = R i j c x := by
  rw [R_apply,zR r,R_apply,R_apply,add_assoc,← map_add]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,basis_apply,ite_eq_right t.1]
  congr 2
  linear_combination (norm := module) -t.expand (z i j x)

theorem R_commute (r : i ≠ j) (t : Triple a b c) (x : Config n) :
    R i j a (R i j b x) = R i j b (R i j a x) := by
  rw [R_other r t,R_other r (show Triple b a c from ⟨t.1.symm,t.2.2.symm,t.2.1.symm⟩)]

def swap (i j : Fin n) (x : Config n) := x - kick i j (z i j x)

theorem swap_eq (r : i ≠ j) (x : Config n) : swap i j x = reindex (Equiv.swap i j) x := by
  funext k
  by_cases e : k = i
  · subst k; simp [swap,reindex,kick_left _ _ _ r,z]
  by_cases y : k = j
  · subst k; simp [swap,reindex,kick_right _ _ _ r,z]
  simp [swap,reindex,kick_apply,e,y,Equiv.swap_apply_of_ne_of_ne e y]

theorem R_swap (r : i ≠ j) (a : Axis) (x : Config n) :
    R i j a (swap i j x) = swap i j (R i j a x) := by
  have u : z i j (swap i j x) = -z i j x := by
    rw [swap,← L_apply,map_sub,L_apply,L_apply,z_kick r]
    module
  rw [R_apply,u,swap,swap,zR r,R_apply]
  simp only [PiLp.neg_apply,neg_smul,map_sub,map_neg,map_smul]
  module

end KacLandau.JointFisher.Angular.Full
end
