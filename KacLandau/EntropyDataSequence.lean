import KacLandau.EntropyDataCore

/-!
# A normalized Gaussian perturbation with weighted error control

The mass of the bounded compact core differs from one by at most ε.
Adding ε times the Maxwellian thus gives a normalizing constant between
one and one plus 2ε. This also controls the error in the kinetic moment.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix

variable {M : ℝ} {P : PDF Velocity}

def weightFactor (P : PDF Velocity) :=
  1 + (∫ x, Equilibrium.law x * size x) + 2 * (∫ x, P x * size x)

theorem weightFactor_ge (P : PDF Velocity) : 1 ≤ weightFactor P := by
  have u (Q : PDF Velocity) : 0 ≤ ∫ x, Q x * size x :=
    integral_nonneg fun x => mul_nonneg (Q.nonneg _) (size_pos _).le
  unfold weightFactor
  linarith [u P,u Equilibrium.law]

theorem weighted_approx (ip : Integrable kinetic P.prob) (m : 0 ≤ M)
    (b : ∀ᵐ x, P x ≤ M) {ε : ℝ} (p : 0 < ε) (l : ε ≤ 1) :
    ∃ Q : PDF Velocity, ContDiff ℝ ∞ Q.val ∧ GaussianBounds Q ∧
      (∀ x, Q x ≤ initialCap M) ∧ Integrable (fun x => |Q x - P x| * size x) ∧
      (∫ x, |Q x - P x| * size x) ≤ ε * weightFactor P := by
  obtain ⟨g,k,d,r,j,wg⟩ := weighted_core ip m b p
  have i : Integrable g := d.continuous.integrable_of_hasCompactSupport k
  have a : lOne (P.val - g) ≤ ε :=
    (integral_mono (P.int.sub i).abs j (fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (size_ge x))).trans wg
  have u : |1 - ∫ x, g x| ≤ ε := by
    rw [← P.mass,← integral_sub P.int i]
    exact abs_integral_le_integral_abs.trans a
  let Z := (∫ x, g x) + ε
  have z : 1 ≤ Z := by unfold Z; linarith [(abs_le.mp u).2]
  have zp := zero_lt_one.trans_le z
  let G := Equilibrium.law
  let f := fun x => g x + ε * G x
  have y : Integrable f := i.add (G.int.const_mul ε)
  have t : ContDiff ℝ ∞ f := d.add (contDiff_const.mul maxwell_smooth)
  have w (x) : 0 ≤ f x := add_nonneg (r x).1 (mul_nonneg p.le (G.nonneg x))
  have v : (∫ x, f x) = Z := by
    unfold f Z
    rw [integral_add i (G.int.const_mul ε),integral_const_mul,G.mass,mul_one]
  let Q : PDF Velocity := {
    val x := f x / Z
    meas := t.continuous.measurable.div_const _
    nonneg x := div_nonneg (w x) zp.le
    int := y.div_const _
    mass := by rw [integral_div,v,div_self zp.ne'] }
  have e (x) : Q x ≤ f x := div_le_self (w x) z
  refine ⟨Q,t.div_const _,?_,?_,?_⟩
  · obtain ⟨C,h⟩ := core_le_gaussian k d.continuous
    refine ⟨ε / Z,C + ε,div_pos p zp,fun x => ⟨?_,(e x).trans ?_⟩⟩
    · change _ ≤ (g x + ε * G x) / Z
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (r x).1) zp.le
    · rw [add_mul]
      exact add_le_add (h x) le_rfl
  · exact fun x => (e x).trans (add_le_add (r x).2
      ((mul_le_of_le_one_left (G.nonneg x) l).trans (Equilibrium.bounded x)))
  · have upper : Z-1 ≤ 2*ε := by unfold Z; linarith [(abs_le.mp u).1]
    have er (x) : |Q x - P x| ≤ |P x - g x| + ε * G x + 2*ε * P x := by
      have eq : Q x * Z = g x + ε * G x := div_mul_cancel₀ _ zp.ne'
      refine (le_mul_of_one_le_right (abs_nonneg _) z).trans ?_
      rw [← abs_of_pos zp,← abs_mul,sub_mul,eq,abs_le]
      constructor <;> linarith [le_abs_self (P x - g x),neg_le_abs (P x - g x),
        mul_nonneg p.le (G.nonneg x),mul_le_mul_of_nonneg_right upper (P.nonneg x),
        mul_le_mul_of_nonneg_right z (P.nonneg x)]
    have bnd (x) : |Q x - P x| * size x ≤ |P x - g x| * size x +
        ε * (G x * size x) + 2*ε * (P x * size x) := by
      simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (er x) (size_pos x).le
    have J := (j.add (gaussian_size_integral.const_mul ε)).add
      ((size_integral ip).const_mul (2*ε))
    have q : Integrable (fun x => |Q x - P x| * size x) :=
      J.mono_nonneg ((Q.int.sub P.int).abs.1.mul size_cont.aestronglyMeasurable)
        (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (size_pos x).le) (ae_of_all _ bnd)
    refine ⟨q,(integral_mono q J bnd).trans ?_⟩
    rw [integral_add' (j.add (gaussian_size_integral.const_mul ε)) ((size_integral ip).const_mul _),
      integral_add' j (gaussian_size_integral.const_mul ε),integral_const_mul,integral_const_mul]
    unfold weightFactor
    linarith

theorem weighted_sequence (ip : Integrable kinetic P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ Q : ℕ → PDF Velocity, InitialApproximation P M Q ∧
      ∀ j, Integrable (fun x => |Q j x - P x| * size x) ∧
        (∫ x, |Q j x - P x| * size x) ≤ (1/2)^j := by
  let δ (j : ℕ) := min (shrink j) ((1/2)^j)
  have z := zero_lt_one.trans_le (weightFactor_ge P)
  have p (j) : 0 < δ j / weightFactor P :=
    div_pos (lt_min (shrink_pos j) (by positivity)) z
  have u (j) := (div_le_self (show 0 ≤ δ j from
    le_min (shrink_pos j).le (by positivity)) (weightFactor_ge P)).trans
    ((min_le_left _ _).trans (shrink_le j))
  choose Q d g c i h using fun j => weighted_approx ip m b (p j) (u j)
  have k (j) : (∫ x, |Q j x - P x| * size x) ≤ δ j :=
    (h j).trans_eq (div_mul_cancel₀ _ z.ne')
  refine ⟨Q,⟨d,g,c,fun j => ?_⟩,fun j => ⟨i j,(k j).trans (min_le_right _ _)⟩⟩
  refine (integral_mono ((Q j).int.sub P.int).abs (i j)
    (fun x => le_mul_of_one_le_right (abs_nonneg _) (size_ge x))).trans ((k j).trans ?_)
  exact (min_le_left _ _).trans (by linarith [shrink_pos j])

end KacLandau.Appendix
end
