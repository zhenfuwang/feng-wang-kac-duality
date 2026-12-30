import KacLandau.HierarchyIdentifyWeakStar

/-! # A bounded variational functional on the admissible pairings -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


namespace ScalarPair
variable {F G H : ℝ → Config n → ℝ} {U : ℕ → ℝ → Config n → ℝ} {B : ℝ}


theorem Trial.mixed (u : Trial f T G F B) (i : Integrable (size f G) (times T)) :
    MixedTest (times T) volume (lift f (direction f G F)) := by
  have e : lift f (direction f G F) =
      fun z => size f G z.1 * lift f F z := by
    funext z; unfold lift direction; ring
  have m : AEStronglyMeasurable (lift f (direction f G F)) ((times T).prod volume) := by
    rw [e]
    exact (i.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul u.cap.meas
  refine ⟨m,?_,?_⟩
  · rw [e]
    filter_upwards [u.cap.slices] with t j
    exact j.const_mul _
  refine (i.mul_const |B|).mono_nonneg (mass_meas m).aemeasurable.sqrt.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [u.bound] with t b
  simp only [lift_mass,direction,mul_pow,integral_const_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show 0 ≤ size f G t from Real.sqrt_nonneg _)]
  have a := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq_eq_abs] at a
  exact mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg _)

def benefit (f : Curve) (G F : ℝ → Config n → ℝ) (t : ℝ) :=
  Compactness.timePair f F G t - size f G t * energy f F t

def value (f : Curve) (T : ℝ) (G F : ℝ → Config n → ℝ) :=
  ∫ t, benefit f G F t ∂times T

theorem Trial.cost (u : Trial f T G F B) (i : Integrable (size f G) (times T)) :
    Integrable (fun t => size f G t * energy f F t) (times T) := by
  have m : AEStronglyMeasurable (energy f F) (times T) := by
    rw [show energy f F = Compactness.mass volume (lift f F) from (funext (lift_mass f F)).symm]
    exact mass_meas u.cap.meas
  exact (i.mul_const (B^2)).mono_nonneg (i.aestronglyMeasurable.mul m)
    (ae_of_all _ fun t => mul_nonneg (Real.sqrt_nonneg _) (energy_nonneg _ _ _))
    (u.bound.mono fun t b => mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _))

theorem Trial.integrable (u : Trial f T G F B) (i : Integrable (size f G) (times T)) :
    Integrable (benefit f G F) (times T) :=
  u.pairing.sub (u.cost i)

theorem Trial.upper (u : Trial f T G F B)
    (g : ∀ᵐ t ∂times T, MemLp (G t) 2 (law n (f t).prob))
    (i : Integrable (size f G) (times T)) :
    value f T G F ≤ ∫ t, size f G t ∂times T := by
  refine integral_mono_ae (u.integrable i) i ?_
  filter_upwards [g,u.slices] with t a b
  have e : size f F t ≤ 1 + energy f F t := by
    have q : size f F t ^ 2 = energy f F t := Real.sq_sqrt (energy_nonneg _ _ _)
    nlinarith [sq_nonneg (size f F t - 1/2)]
  have d := ((le_abs_self _).trans (pairing_bound b a)).trans
    (mul_le_mul_of_nonneg_right e (show 0 ≤ size f G t from Real.sqrt_nonneg _))
  unfold benefit
  linarith

theorem Trial.increment (u : Trial f T G F B) (v : Trial f T G H A)
    (g : ∀ᵐ t ∂times T, MemLp (G t) 2 (law n (f t).prob))
    (i : Integrable (size f G) (times T)) (c : ℝ) :
    value f T G F + c*(∫ t, Compactness.timePair f H G t ∂times T) -
      2*c*(∫ t, Compactness.timePair f H (direction f G F) t ∂times T) -
      c^2*((∫ t, size f G t ∂times T)*A^2) ≤ value f T G (perturb F H c) := by
  have j : Integrable (Compactness.timePair f H (direction f G F)) (times T) := by
    rw [lift_pair]
    exact (Compactness.pairing v.cap (u.mixed i)).1
  have a := u.integrable i
  have b := v.pairing.const_mul c
  have d := j.const_mul (2*c)
  have l := (i.mul_const (A^2)).const_mul (c^2)
  unfold value
  rw [← integral_const_mul,← integral_const_mul,← integral_mul_const,← integral_const_mul,
    ← integral_add' a b,← integral_sub' (a.add b) d,← integral_sub' ((a.add b).sub d) l]
  refine integral_mono_ae (((a.add b).sub d).sub l) ((u.add v g c).integrable i) ?_
  filter_upwards [g,u.slices,v.slices,v.bound] with t p q r s
  have e : Compactness.timePair f H (direction f G F) t =
      size f G t * Compactness.timePair f H F t := by
    unfold Compactness.timePair direction
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [benefit,Pi.sub_apply,Pi.add_apply,e,energy_perturb q r,pairing_perturb q r p]
  linarith only [mul_le_mul_of_nonneg_left s
    (mul_nonneg (sq_nonneg c) (show 0 ≤ size f G t from Real.sqrt_nonneg _))]

end ScalarPair

end KacLandau.Hierarchy.Exchange.Identify
end
