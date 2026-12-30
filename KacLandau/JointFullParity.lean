import KacLandau.JointFullConjugate

/-! # Parity of the angular derivatives of a symmetric pair function -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def EvenPair (i j : Fin n) (f : Config n → ℝ) := ∀ x, f (swap i j x) = f x

def Parity (i j : Fin n) (a : Axis) (u : ℝ) (f : Config n → ℝ) :=
  ∀ x, f (R i j a x) = u * f x

variable {u v : ℝ}

theorem EvenPair.projected (e : EvenPair i j f) (r : i ≠ j) (a : Axis) (u : ℝ) :
    EvenPair i j (project i j a u f) := by
  intro x
  simp only [project,R_swap r,e _]

theorem EvenPair.deriv (e : EvenPair i j f) (r : i ≠ j) (d : ContDiff ℝ 1 f) (a b : Axis) :
    EvenPair i j (X i j a b f) := by
  let S : Config n →L[ℝ] Config n :=
    ContinuousLinearMap.id ℝ _ - (kick i j).comp (L i j)
  have m (x) : S x = swap i j x := rfl
  have k (x) : z i j (S x) = - z i j x := by
    rw [m,swap,← L_apply,map_sub,L_apply,L_apply,z_kick r]; module
  have j' (x : Config n) : S (firstV (i,j,a,b) x) = firstV (i,j,a,b) (S x) := by
    change S (kick i j ((1/2:ℝ) • spin a b (z i j x))) =
      kick i j ((1/2:ℝ) • spin a b (z i j (S x)))
    rw [k,m,swap,z_kick r,two_smul,map_add]
    simp only [spin,PiLp.neg_apply,neg_smul,map_sub,map_smul,map_neg]
    module
  intro x
  have v := ((d.differentiable one_ne_zero (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv
  rw [show f ∘ S = f from funext e] at v
  change fderiv ℝ f (S x) (firstV (i,j,a,b) (S x)) = fderiv ℝ f x _
  rw [← j']
  exact (congrArg (fun l : Config n →L[ℝ] ℝ => l (firstV (i,j,a,b) x)) v).symm

theorem projected (r : i ≠ j) (a : Axis) (f : Config n → ℝ) (m : u = 1 ∨ u = -1) :
    Parity i j a u (project i j a u f) := by
  intro x
  simp only [project,R_R r]
  rcases m with rfl|rfl <;> ring

theorem Parity.projected (m : Parity i j a u f) (r : i ≠ j) (t : Triple a b c) (v : ℝ) :
    Parity i j a u (project i j b v f) := by
  intro x
  simp only [project,← R_commute r t,m _]
  ring

theorem Parity.other (m : Parity i j a u f) (l : Parity i j b v f)
    (r : i ≠ j) (t : Triple a b c) : Parity i j c (u*v) f := by
  intro x
  rw [← R_other r t,m _,l _,mul_assoc]

theorem Parity.deriv (m : Parity i j c u f) (r : i ≠ j) (d : ContDiff ℝ 1 f)
    (a b : Axis) : Parity i j c (sign c a b * u) (X i j a b f) := by
  intro x
  have o := X_R r a b c d x
  rw [show f ∘ R i j c = fun y => u * f y from funext m] at o
  unfold X tangent at o ⊢
  rw [fderiv_const_mul (d.differentiable one_ne_zero x),
    _root_.smul_apply,smul_eq_mul] at o
  rcases sign_mem c a b with h|h <;> rw [h] at o ⊢ <;> linarith

theorem Parity.vanish (m : Parity i j a (-1) f) (e : EvenPair i j f) (x)
    (z' : Z i j a x = 0) : f x = 0 := by
  change z i j x a = 0 at z'
  have k : R i j a x = swap i j x := by simp [R_apply,z',swap,sub_eq_add_neg]
  have h := m x
  rw [k,e x] at h
  linarith

end KacLandau.JointFisher.Angular.Full
end
