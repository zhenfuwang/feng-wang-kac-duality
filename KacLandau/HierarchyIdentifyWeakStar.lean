import KacLandau.HierarchyIdentifySequence

/-! # Scalar-pairing tests for a moving reference measure -/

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


def energy (f : Curve) (F : ℝ → Config n → ℝ) (t : ℝ) :=
  ∫ x, F t x ^ 2 ∂law n (f t).prob

def size (f : Curve) (G : ℝ → Config n → ℝ) (t : ℝ) :=
  √(energy f G t)

def perturb (F H : ℝ → Config n → ℝ) (c : ℝ) (t : ℝ) (x : Config n) :=
  F t x + c * H t x

def direction (f : Curve) (G F : ℝ → Config n → ℝ) (t : ℝ) (x : Config n) :=
  size f G t * F t x

theorem pairing_bound (u : MemLp (F t) 2 (law n (f t).prob))
    (g : MemLp (G t) 2 (law n (f t).prob)) :
    |Compactness.timePair f F G t| ≤ size f F t * size f G t := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := F t) (g := G t) (μ := law n (f t).prob)
    (by simpa only [ENNReal.ofReal_ofNat] using u)
    (by simpa only [ENNReal.ofReal_ofNat] using g)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,size,energy] using h

theorem energy_nonneg (f : Curve) (F : ℝ → Config n → ℝ) (t : ℝ) :
    0 ≤ energy f F t := integral_nonneg fun _ => sq_nonneg _

theorem energy_perturb (u : MemLp (F t) 2 (law n (f t).prob))
    (v : MemLp (H t) 2 (law n (f t).prob)) (c : ℝ) :
    energy f (perturb F H c) t =
    energy f F t + 2*c*Compactness.timePair f H F t + c^2*energy f H t := by
  have e (x) : perturb F H c t x ^ 2 =
      F t x ^ 2 + 2*c*(H t x * F t x) + c^2 * H t x ^ 2 := by unfold perturb; ring
  have q := (v.integrable_mul u).const_mul (2*c)
  simp only [energy,Compactness.timePair,e]
  rw [integral_add (f := fun x => F t x ^ 2 + 2*c*(H t x*F t x))
    (g := fun x => c^2 * H t x ^ 2) (u.integrable_sq.add q) (v.integrable_sq.const_mul _),
    integral_add (g := fun x => 2*c*(H t x*F t x)) u.integrable_sq q,
    integral_const_mul,integral_const_mul]

theorem pairing_perturb (u : MemLp (F t) 2 (law n (f t).prob))
    (v : MemLp (H t) 2 (law n (f t).prob)) (g : MemLp (G t) 2 (law n (f t).prob)) (c : ℝ) :
    Compactness.timePair f (perturb F H c) G t =
      Compactness.timePair f F G t + c*Compactness.timePair f H G t := by
  simp only [Compactness.timePair,perturb,add_mul,mul_assoc]
  rw [integral_add (f := fun x => F t x * G t x) (g := fun x => c*(H t x*G t x))
    (u.integrable_mul g) ((v.integrable_mul g).const_mul _),integral_const_mul]

structure Trial (f : Curve) (T : ℝ) (G F : ℝ → Config n → ℝ) (B : ℝ) : Prop where
  cap : Cap (times T) volume (lift f F) B
  slices : ∀ᵐ t ∂times T, MemLp (F t) 2 (law n (f t).prob)
  pairing : Integrable (Compactness.timePair f F G) (times T)

theorem Trial.bound (u : Trial f T G F B) :
    ∀ᵐ t ∂times T, energy f F t ≤ B^2 := by
  simpa only [lift_mass,energy] using u.cap.bound

theorem Trial.add (u : Trial f T G F B) (v : Trial f T G H A)
    (g : ∀ᵐ t ∂times T, MemLp (G t) 2 (law n (f t).prob)) (c : ℝ) :
    Trial f T G (perturb F H c) (|B| + |c| * |A|) := by
  have e : lift f (perturb F H c) = fun z => lift f F z + c*lift f H z := by
    funext z; unfold lift perturb; ring
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [e]
    exact u.cap.meas.add (aestronglyMeasurable_const.mul v.cap.meas)
  · rw [e]
    filter_upwards [u.cap.slices,v.cap.slices] with t i j
    exact i.add (j.const_mul c)
  · filter_upwards [u.slices,v.slices,u.bound,v.bound] with t i j a b
    rw [lift_mass]
    change energy f (perturb F H c) t ≤ _
    rw [energy_perturb i j]
    have z := (pairing_bound j i).trans (mul_le_mul (Real.sqrt_le_sqrt b)
      (Real.sqrt_le_sqrt a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at z
    have w : c * Compactness.timePair f H F t ≤ |c| * (|A| * |B|) :=
      (le_abs_self (c * Compactness.timePair f H F t)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left z (abs_nonneg c))
    rw [add_sq,mul_pow,sq_abs,sq_abs,sq_abs]
    linarith only [a,w,mul_le_mul_of_nonneg_left b (sq_nonneg c)]
  · filter_upwards [u.slices,v.slices] with t i j
    exact i.add (j.const_mul c)
  refine (u.pairing.add (v.pairing.const_mul c)).congr ?_
  filter_upwards [u.slices,v.slices,g] with t i j k
  exact (pairing_perturb i j k c).symm

end ScalarPair

end KacLandau.Hierarchy.Exchange.Identify
end
