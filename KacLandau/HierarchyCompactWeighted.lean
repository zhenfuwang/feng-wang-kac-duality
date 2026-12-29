import KacLandau.HierarchyCompactTests
import KacLandau.Correlations

/-!
# Compactness with a moving product weight

Multiply by the square root of the product density, work on the fixed
Lebesgue space, then divide back. Where the density vanishes all test
pairings are zero. No positivity of the initial density is required.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Compactness

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ} {B : ℝ} {f : Curve}

def lift (f : Curve) {n : ℕ} (u : ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  √((f z.1).tensor n z.2) * u z.1 z.2

def unlift (f : Curve) {n : ℕ} (v : ℝ × Config n → ℝ) (t : ℝ) (x : Config n) :=
  v (t,x) / √((f t).tensor n x)

def timePair (f : Curve) {n : ℕ} (u g : ℝ → Config n → ℝ) (t : ℝ) :=
  ∫ x, u t x * g t x ∂law n (f t).prob

theorem lift_pair (f : Curve) (u g : ℝ → Config n → ℝ) :
    timePair f u g = pairAt volume (lift f u) (lift f g) := by
  funext t
  rw [timePair,← PDF.prob_tensor,PDF.expect,pairAt]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [lift,mul_mul_mul_comm (√((f t).tensor n x)) (u t x),
    Real.mul_self_sqrt (((f t).tensor n).nonneg x)]

theorem unlift_pair (f : Curve) (v : ℝ × Config n → ℝ) (g : ℝ → Config n → ℝ) :
    timePair f (unlift f v) g = pairAt volume v (lift f g) := by
  rw [lift_pair]
  funext t
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [lift,unlift]
  by_cases e : √((f t).tensor n x) = 0
  · simp only [e,zero_mul,mul_zero]
  rw [mul_div_cancel₀ _ e]

theorem lift_mass (f : Curve) (u : ℝ → Config n → ℝ) (t : ℝ) :
    mass volume (lift f u) t = ∫ x, u t x ^ 2 ∂law n (f t).prob := by
  simp only [mass,lift,mul_pow,Real.sq_sqrt (((f t).tensor n).nonneg _),
    ← PDF.prob_tensor,PDF.expect]

theorem lift_slice (f : Curve) (u : ℝ → Config n → ℝ) (t : ℝ)
    (m : Measurable (u t)) (i : MemLp (u t) 2 (law n (f t).prob)) :
    MemLp (fun x => lift f u (t,x)) 2 := by
  have b := i.integrable_sq
  rw [← PDF.prob_tensor,PDF.expect_int] at b
  apply (memLp_two_iff_integrable_sq ((((f t).tensor n).meas.sqrt.mul m).aestronglyMeasurable)).mpr
  simpa only [Pi.mul_apply,mul_pow,Real.sq_sqrt (((f t).tensor n).nonneg _)] using b

theorem unlift_slice (f : Curve) {v : ℝ × Config n → ℝ} (m : Measurable v) (t : ℝ)
    (i : MemLp (fun x => v (t,x)) 2) (b : mass volume v t ≤ B^2) :
    MemLp (unlift f v t) 2 (law n (f t).prob) ∧
      (∫ x, unlift f v t x ^ 2 ∂law n (f t).prob) ≤ B^2 := by
  let P := (f t).tensor n
  have d : Measurable (unlift f v t) :=
    (m.comp measurable_prodMk_left).div P.meas.sqrt
  have e (x) : P x * unlift f v t x ^ 2 ≤ v (t,x)^2 := by
    change P x * (v (t,x) / √(P x))^2 ≤ _
    rw [div_pow,Real.sq_sqrt (P.nonneg x)]
    rcases (P.nonneg x).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact sq_nonneg _
    rw [mul_div_cancel₀ _ h.ne']
  have j := i.integrable_sq.mono_nonneg (P.meas.mul (d.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (P.nonneg x) (sq_nonneg _)) (ae_of_all _ e)
  rw [← PDF.prob_tensor,PDF.expect]
  exact ⟨(memLp_two_iff_integrable_sq d.aestronglyMeasurable).mpr (P.expect_int.mpr j),
    (integral_mono j i.integrable_sq e).trans b⟩

/-- Weak-star compactness for simultaneous families of moving product
measures. The same subsequence works at every level and for every test. -/
theorem weighted (w : ∀ n : ℕ, ℕ → ℝ → Config n → ℝ)
    (h : ∀ n j, Cap μ volume (lift f (w n j)) B) :
    ∃ (φ : ℕ → ℕ) (v : ∀ n, ℝ → Config n → ℝ), StrictMono φ ∧ ∀ n,
      (∀ᵐ t ∂μ, MemLp (v n t) 2 (law n (f t).prob) ∧
        (∫ x, v n t x ^ 2 ∂law n (f t).prob) ≤ B^2) ∧
      ∀ g : ℝ → Config n → ℝ, MixedTest μ volume (lift f g) →
        Integrable (timePair f (v n) g) μ ∧
        Tendsto (fun j => ∫ t, timePair f (w n (φ j)) g t ∂μ)
          atTop (𝓝 (∫ t, timePair f (v n) g t ∂μ)) := by
  obtain ⟨φ,z,m,d⟩ := compact_l2 (Y := Config) (fun _ => volume)
    (fun n j => lift f (w n j)) h
  refine ⟨φ,fun n => unlift f (z n),m,fun n => ?_⟩
  obtain ⟨p,b,l⟩ := d n
  constructor
  · filter_upwards [b.slices,b.bound] with t it bt
    exact unlift_slice f p t it bt
  intro g j
  simp only [unlift_pair,lift_pair f (w n _)]
  exact ⟨(pairing b j).1,l.mixed (fun i => h n (φ i)) b j⟩

end KacLandau.Hierarchy.Compactness
end
