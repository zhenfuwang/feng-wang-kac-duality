import KacLandau.JointFullGap

/-! # The same gap on the image under the rotation generator -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def normQ (w f : Config n → ℝ) := Q w (fun x => f x ^ 2)

theorem normQ_nn (h : Weight i j w) (f : Config n → ℝ) :
    0 ≤ normQ w f := h.pos fun _ => sq_nonneg _

theorem gap_deriv (h : Weight i j w) (r : i ≠ j) (s : a ≠ b) (d : ContDiff ℝ 2 f)
    (v : ∀ x, Z i j a x = 0 → f x = 0) (u : ∀ x, Z i j b x = 0 → f x = 0) :
    4 * normQ w (X i j a b f) ≤ normQ w (X i j a b (X i j a b f)) := by
  have m := gap h r s d v u
  let G := X i j a b f
  have dg : ContDiff ℝ 1 G := X_diff i j a b d
  let H := X i j a b G
  let R := X i j a b (fun y => f y * G y)
  have r0 : Q w R = 0 := h.zero a b ((one d).mul dg)
  have c : Continuous H := X_cont i j a b dg
  have j' : Continuous R := X_cont i j a b ((one d).mul dg)
  have cf := d.continuous
  have cg := dg.continuous
  have p := h.mono (f := fun x => 8 * G x ^ 2)
    (g := fun x => H x ^ 2 + (16 * f x ^ 2 + 8 * R x))
    (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption)) (fun x => ?_)
  · rw [h.add (f := fun x => H x ^ 2) (g := fun x => 16 * f x ^ 2 + 8 * R x)
      (by fun_prop) (by fun_prop),h.add (f := fun x => 16 * f x ^ 2)
      (g := fun x => 8 * R x) (by fun_prop) (by fun_prop),
      Weight.scale,Weight.scale,Weight.scale,r0] at p
    change 4 * normQ w G ≤ normQ w H
    unfold normQ
    change 4 * Q w (fun x => f x ^ 2) ≤ Q w (fun x => G x ^ 2) at m
    linarith only [p,m]
  have e : R x = G x * G x + f x * H x := X_mul _ _ _ _ (one d) dg x
  rw [e]
  nlinarith only [sq_nonneg (H x + 4 * f x)]

end KacLandau.JointFisher.Angular.Full
end
