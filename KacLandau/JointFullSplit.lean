import KacLandau.JointFullParity

/-! # Orthogonal splitting of the angular energy under a half turn -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


def E (i j : Fin n) (w f : Config n → ℝ) := ∑ a, normQ w (v i j f a)

def D (i j : Fin n) (a b : Axis) (w f : Config n → ℝ) :=
  E i j w (X i j a b f) - 4 * normQ w (X i j a b f)

variable {u : ℝ}

theorem sign_product (m : u = 1 ∨ u = -1) (c a b : Axis) :
    u * sign c a b = 1 ∨ u * sign c a b = -1 := by
  rcases m with rfl|rfl <;> rcases sign_mem c a b with h|h <;> rw [h] <;> norm_num

theorem norm_split (h : Weight i j w) (t : Triple a b c) (m : u = 1 ∨ u = -1)
    (d : Continuous f) :
    normQ w (project i j a u f) + normQ w (project i j a (-u) f) = normQ w f := by
  have k : Continuous (R i j a) := (R i j a).continuous
  have p (s : ℝ) : Continuous (project i j a s f) :=
    (d.add (continuous_const.mul (d.comp k))).div_const _
  have l : Q w (fun x => f (R i j a x) ^ 2) = Q w (fun x => f x ^ 2) := by
    rw [R_half i j t]
    exact h.hit b c _ (f := fun x => f x ^ 2) (d.pow 2)
  unfold normQ
  rw [← h.add (f := fun x => project i j a u f x ^ 2)
    (g := fun x => project i j a (-u) f x ^ 2) ((p u).pow 2) ((p (-u)).pow 2)]
  have e : (fun x => project i j a u f x ^ 2 + project i j a (-u) f x ^ 2) =
      fun x => (1/2:ℝ) * (f x ^ 2 + f (R i j a x) ^ 2) := by
    funext x
    unfold project
    rcases m with rfl|rfl <;> ring
  rw [e,Weight.scale,h.add (f := fun x => f x ^ 2)
    (g := fun x => f (R i j a x) ^ 2) (d.pow 2) ((d.comp k).pow 2),l]
  ring

theorem E_split (h : Weight i j w) (r : i ≠ j) (t : Triple a b c)
    (m : u = 1 ∨ u = -1) (d : ContDiff ℝ 1 f) :
    E i j w (project i j a u f) + E i j w (project i j a (-u) f) = E i j w f := by
  unfold E
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  change normQ w (X i j (axis k).1 (axis k).2 _) + normQ w (X i j (axis k).1 (axis k).2 _) =
    normQ w (X i j (axis k).1 (axis k).2 _)
  rw [X_project r _ _ _ u d,X_project r _ _ _ (-u) d,neg_mul]
  exact norm_split h t (sign_product m _ _ _) (X_cont _ _ _ _ d)

theorem D_split (h : Weight i j w) (r : i ≠ j) (t : Triple a b c)
    (d : ContDiff ℝ 2 f) (k l : Axis) :
    D i j k l w (project i j a 1 f) + D i j k l w (project i j a (-1) f) = D i j k l w f := by
  unfold D
  rw [X_project r _ _ _ 1 (one d),X_project r _ _ _ (-1) (one d),neg_mul,one_mul]
  have q := X_diff i j k l d
  linarith only [E_split h r t (sign_mem a k l) q,norm_split h t (sign_mem a k l) q.continuous]

theorem le_E (h : Weight i j w) (ab : a ≠ b) (f : Config n → ℝ) :
    normQ w (X i j a b f) ≤ E i j w f := by
  have eq : ∃ p, axis p = (a,b) ∨ axis p = (b,a) := by
    revert ab
    revert a b
    decide
  obtain ⟨p,k⟩ := eq
  have v' : normQ w (v i j f p) ≤ E i j w f :=
    single_le_sum (f := fun l => normQ w (v i j f l)) (fun _ _ => normQ_nn h _) (mem_univ p)
  refine le_trans ?_ v'
  unfold v
  rcases k with k|k <;> rw [k]
  change _ ≤ normQ w (X i j b a f)
  rw [X_rev i j b a f]
  simp only [normQ,neg_sq,le_refl]

end KacLandau.JointFisher.Angular.Full
end
