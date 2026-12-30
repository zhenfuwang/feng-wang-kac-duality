import KacLandau.JointFullWeight

/-! # Angular spectral gap for functions vanishing on both coordinate planes -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def Z (i j : Fin n) (a : Axis) : Config n →L[ℝ] ℝ :=
  (EuclideanSpace.proj a : Velocity →L[ℝ] ℝ).comp (L i j)

theorem splitZ (r : i ≠ j) (d : ContDiff ℝ 2 f)
    (v : ∀ x, Z i j a x = 0 → f x = 0) :
    ∃ q : Config n → ℝ, ContDiff ℝ 1 q ∧ ∀ x, f x = Z i j a x * q x := by
  refine divide d _ (unit (i,a)) ?_ v
  simp [Z,L_unit,dz,r]

theorem XZ (r : i ≠ j) (s : a ≠ b) (x : Config n) :
    X i j a b (Z i j a) x = -Z i j b x ∧ X i j a b (Z i j b) x = Z i j a x := by
  simp only [X,tangent,(Z i j a).hasFDerivAt.fderiv,(Z i j b).hasFDerivAt.fderiv]
  have m (y : Velocity) : L i j (kick i j ((1/2:ℝ) • y)) = y := by
    rw [L_apply,z,kick_left _ _ _ r,kick_right _ _ _ r]
    module
  simp only [Z,firstV,ContinuousLinearMap.comp_apply,m]
  simp [spin_apply,s,Ne.symm s,rel,L_apply,z]

theorem first_factor (r : i ≠ j) (s : a ≠ b) {q : Config n → ℝ} (e : ContDiff ℝ 1 q) (y : ∀ x, f x = Z i j a x * q x) (x) :
    let R := fun t => Z i j b t * q t
    f x * X i j a b R x = f x ^ 2 + R x ^ 2 + R x * X i j a b f x := by
  have u : X i j a b f x = -Z i j b x * q x + Z i j a x * X i j a b q x := by
    rw [funext y, X_mul _ _ _ _ (Z i j a).contDiff e,(XZ r s x).1]
  dsimp only
  rw [u,X_mul _ _ _ _ (Z i j b).contDiff e,(XZ r s x).2,y x]
  ring

/-- Ground state identity for the odd-odd sector of each rotation. -/
theorem gap (h : Weight i j w) (r : i ≠ j) (s : a ≠ b) (d : ContDiff ℝ 2 f)
    (v : ∀ x, Z i j a x = 0 → f x = 0) (u : ∀ x, Z i j b x = 0 → f x = 0) :
    4 * Q w (fun x => f x ^ 2) ≤ Q w (fun x => X i j a b f x ^ 2) := by
  obtain ⟨q,e,y⟩ := splitZ r d v
  obtain ⟨p,k,z⟩ := splitZ r d u
  let R := fun t => Z i j b t * q t
  let S := fun t => Z i j a t * p t
  have dr : ContDiff ℝ 1 R := (Z i j b).contDiff.mul e
  have ds : ContDiff ℝ 1 S := (Z i j a).contDiff.mul k
  have fr := (one d).mul dr
  have fs := (one d).mul ds
  have m := h.sub (X_cont i j a b fs) (X_cont i j a b fr)
  rw [h.zero _ _ fs,h.zero _ _ fr,sub_zero] at m
  have n' := h.add (continuous_const (y := (4:ℝ)) |>.mul (d.continuous.pow 2))
    ((X_cont i j a b fs).sub (X_cont i j a b fr))
  change Q w (fun x => 4 * f x ^ 2 + (X i j a b (fun t => f t * S t) x -
    X i j a b (fun t => f t * R t) x)) = Q w (fun x => 4 * f x ^ 2) +
    Q w (fun x => X i j a b (fun t => f t * S t) x - X i j a b (fun t => f t * R t) x) at n'
  rw [m,add_zero,Weight.scale] at n'
  rw [← n']
  refine h.mono ((continuous_const.mul (d.continuous.pow 2)).add
    ((X_cont i j a b fs).sub (X_cont i j a b fr))) ((X_cont i j a b (one d)).pow 2) ?_
  intro x
  have t : f x * X i j a b R x = f x ^ 2 + R x ^ 2 + R x * X i j a b f x :=
    first_factor r s e y x
  have l : f x * -X i j a b S x = f x ^ 2 + S x ^ 2 + S x * -X i j a b f x := by
    rw [← congrFun (X_rev i j b a S) x,← congrFun (X_rev i j b a f) x]
    exact first_factor r s.symm k z x
  have a' : R x * S x = f x ^ 2 := by
    unfold R S
    calc
      _ = (Z i j a x * q x) * (Z i j b x * p x) := by ring
      _ = _ := by rw [← y,← z,sq]
  rw [X_mul _ _ _ _ (one d) ds,X_mul _ _ _ _ (one d) dr]
  nlinarith only [a',t,l,sq_nonneg (X i j a b f x - (S x - R x))]

end KacLandau.JointFisher.Angular.Full
end
