import KacLandau.AppendixInitialSmooth
import KacLandau.Gaussian

/-!
# A normalized Gaussian perturbation of the compact core

A small multiple of the fixed Maxwellian gives strict positivity and
Gaussian tails. The same parameter controls the mass defect of the core,
so the normalization preserves a uniform pointwise bound.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix

def GaussianBounds (Q : PDF Velocity) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ v, c * Equilibrium.law v ≤ Q v ∧ Q v ≤ C * Equilibrium.law v

theorem maxwell_positive (v) : 0 < Equilibrium.law v :=
  mul_pos (inv_pos.mpr Equilibrium.mass_pos) (Equilibrium.pos v)

theorem maxwell_smooth : ContDiff ℝ ∞ Equilibrium.law.val :=
  contDiff_const.mul Equilibrium.smooth

theorem GaussianBounds.positive {Q : PDF Velocity} (a : GaussianBounds Q) (x : Velocity) :
    0 < Q x := by
  obtain ⟨c,_,l,r⟩ := a
  exact (mul_pos l (maxwell_positive x)).trans_le (r x).1

theorem core_le_gaussian {g : Velocity → ℝ} (k : HasCompactSupport g) (d : Continuous g) :
    ∃ C : ℝ, ∀ v, g v ≤ C * Equilibrium.law v := by
  have u : HasCompactSupport (fun v => g v * (Equilibrium.law v)⁻¹) := k.mul_right
  obtain ⟨C,r⟩ := u.exists_bound_of_continuous (d.mul
    (maxwell_smooth.continuous.inv₀ fun x => (maxwell_positive x).ne'))
  refine ⟨C,fun v => (div_le_iff₀ (maxwell_positive v)).mp ?_⟩
  rw [div_eq_mul_inv]
  exact (le_abs_self _).trans (r v)

def initialCap (M : ℝ) := 2*M + 1 + Equilibrium.cap

theorem density_approx (P : PDF Velocity) {M : ℝ} (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M)
    {ε : ℝ} (p : 0 < ε) (l : ε ≤ 1) :
    ∃ Q : PDF Velocity, ContDiff ℝ ∞ Q.val ∧ GaussianBounds Q ∧
      (∀ x, Q x ≤ initialCap M) ∧ lOne (Q.val - P.val) ≤ 4 * ε := by
  obtain ⟨g,k,d,r,a⟩ := smooth_core P m b p
  have i : Integrable g := d.continuous.integrable_of_hasCompactSupport k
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
  · have h (x) : |Q x - P x| ≤ |P x - g x| + (f x - Q x) + ε * G x := by
      have h₁ := e x
      have h₂ : f x = g x + ε * G x := rfl
      rw [abs_le]
      constructor <;> linarith [le_abs_self (P x - g x),neg_le_abs (P x - g x),
        mul_nonneg p.le (G.nonneg x)]
    refine (integral_mono (Q.int.sub P.int).abs
      (((P.int.sub i).abs.add (y.sub Q.int)).add (G.int.const_mul ε)) h).trans ?_
    rw [integral_add' ((P.int.sub i).abs.add (y.sub Q.int)) (G.int.const_mul ε),
      integral_add' (P.int.sub i).abs (y.sub Q.int),integral_sub' y Q.int,Q.mass,v,
      integral_const_mul,G.mass]
    change lOne (P.val - g) + (Z-1) + ε * 1 ≤ 4 * ε
    unfold Z
    linarith [(abs_le.mp u).1]

end KacLandau.Appendix
end
