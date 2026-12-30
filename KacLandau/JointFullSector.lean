import KacLandau.JointFullSplit

/-! # Angular Hessian bound in the four parity sectors of an even function -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


theorem sector_odd (h : Weight i j w) (r : i ≠ j) (s : a ≠ b)
    (d : ContDiff ℝ 2 f) (e : EvenPair i j f)
    (p : Parity i j a (-1) f) (q : Parity i j b (-1) f) :
    4 * normQ w f ≤ E i j w f :=
  (gap h r s d (p.vanish e) (q.vanish e)).trans (le_E h s f)

theorem sector (h : Weight i j w) (r : i ≠ j) (t : Triple a b c)
    (d : ContDiff ℝ 3 f) (e : EvenPair i j f)
    {u v : ℝ} (m : u = 1 ∨ u = -1) (l : v = 1 ∨ v = -1)
    (p : Parity i j a u f) (q : Parity i j b v f) :
    0 ≤ D i j a b w f := by
  have z := p.deriv r (one d) a b
  have y := q.deriv r (one d) a b
  have x := z.other y r t
  rw [show sign a a b = -1 by simp [sign,sigma,t.1],neg_one_mul] at z x
  rw [show sign b a b = -1 by simp [sign,sigma,t.1.symm],neg_one_mul] at y x
  have g := tangent_two (i,j,a,b) d
  have e' := e.deriv r (one d) a b
  apply sub_nonneg.mpr
  rcases m with rfl|rfl <;> rcases l with rfl|rfl
  · exact sector_odd h r t.1 g e' z y
  · rw [neg_neg,mul_one] at x
    exact sector_odd h r t.2.2 g e' x z
  · rw [neg_neg,one_mul] at x
    exact sector_odd h r t.2.1 g e' y x
  · exact (gap_deriv h r t.1 (d.of_le (by decide)) (p.vanish e) (q.vanish e)).trans
      (le_E h t.1 _)

theorem component (h : Weight i j w) (r : i ≠ j) (t : Triple a b c)
    (d : ContDiff ℝ 3 f) (e : EvenPair i j f) :
    4 * normQ w (X i j a b f) ≤ E i j w (X i j a b f) := by
  have k (u : ℝ) (m : u = 1 ∨ u = -1) :
      0 ≤ D i j a b w (project i j a u f) := by
    have df := project_diff i j a u d
    rw [← D_split h r t.rotate (df.of_le (by decide)) a b]
    have k' (v : ℝ) (l : v = 1 ∨ v = -1) :=
      sector h r t (project_diff i j b v df)
        ((e.projected r a u).projected r b v) m l
        ((projected r a f m).projected r t v)
        (projected r b (project i j a u f) l)
    exact add_nonneg (k' 1 (Or.inl rfl)) (k' (-1) (Or.inr rfl))
  apply sub_nonneg.mp
  change 0 ≤ D i j a b w f
  rw [← D_split h r t (d.of_le (by decide))]
  exact add_nonneg (k 1 (Or.inl rfl)) (k (-1) (Or.inr rfl))

/-- The constant four suffices for the full Coulomb range. -/
theorem spectral (h : Weight i j w) (r : i ≠ j) (d : ContDiff ℝ 3 f) (e : EvenPair i j f) :
    4 * E i j w f ≤ ∑ a, E i j w (v i j f a) := by
  rw [E,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have t : ∀ k, Triple (axis k).1 (axis k).2 k := by unfold Triple; decide
  exact component h r (t a) d e

end KacLandau.JointFisher.Angular.Full
end
