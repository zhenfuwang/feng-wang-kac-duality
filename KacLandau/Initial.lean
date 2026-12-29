import KacLandau.WeakPartial

/-! # Finite weighted Fisher information at time zero -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

def infoDensity (γ : ℝ) (P : PDF Velocity) (p : Velocity → Vec) (v : Velocity) :=
  P v * (br (fisherOrder γ) v * vecSq (p v))

def information (γ : ℝ) (P : PDF Velocity) (p : Velocity → Vec) :=
  ∫ v, infoDensity γ P p v

theorem infoDensity_nn (γ P p v) : 0 ≤ infoDensity γ P p v :=
  mul_nonneg (P.nonneg _) (mul_nonneg (br_pos _ _).le (vecSq_nn _))

theorem information_nn (γ P p) : 0 ≤ information γ P p := integral_nonneg (infoDensity_nn _ _ _)

/-- A version of the score on the support. Values off the support are immaterial. -/
structure InitialScore (γ : ℝ) (P : PDF Velocity) (p : Velocity → Vec) : Prop where
  meas : ∀ i, Measurable (fun v => p v i)
  weak : ∀ i, WeakPartial i P.val (fun v => P v * p v i)
  finite : Integrable (fun v => br (fisherOrder γ) v * vecSq (p v)) P.prob

def FiniteFisher (γ : ℝ) (P : PDF Velocity) := ∃ p, InitialScore γ P p

namespace InitialScore

variable {γ : ℝ} {P : PDF Velocity} {p : Velocity → Vec} (h : InitialScore γ P p)
include h

theorem int : Integrable (infoDensity γ P p) := P.expect_int.mp h.finite

theorem int_partial (i) : Integrable (fun v => P v * p v i) := by
  rw [← P.expect_int]
  refine ((integrable_const (1:ℝ)).fun_add h.finite).mono' (h.meas i).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs]
  have b := le_mul_of_one_le_left (vecSq_nn (p v))
    (br_ge ((theta_nn γ).trans (theta_fisher γ)) v)
  nlinarith only [b,vecSq_le (p v) i,sq_abs (p v i),sq_nonneg (|p v i| - 1)]

theorem ibp {F : Axis → Velocity → ℝ} (a : ∀ i, ShortTest (F i)) :
    NullIntegral (fun v => P v * divergence F v + ∑ i, P v * p v i * F i v) := by
  have k (i) := ((a i).r₁ i).right_int P.int
  have m (i) := (a i).r.right_int (h.int_partial i)
  have l := integrable_finsetSum univ (fun i _ => k i)
  have r := integrable_finsetSum univ (fun i _ => m i)
  simp only [divergence,mul_sum]
  refine ⟨l.fun_add r,?_⟩
  rw [integral_add l r,integral_finsetSum _ (fun i _ => k i),integral_finsetSum _ (fun i _ => m i),
    ← sum_add_distrib]
  exact sum_eq_zero fun i _ => by
    rw [(h.weak i).short P.int (h.int_partial i) (a i),neg_add_cancel]

end InitialScore

theorem Spatial.flux_short {γ : ℝ} {f : Velocity → ℝ} (s : Spatial γ f) (i) :
    ShortTest (fun v => flux γ f v i) :=
  ⟨s.flux_diff i,s.flux_rapid i,fun k => s.flux_rapid_dx i k⟩

theorem Profile.weak {f φ : Velocity → ℝ} (s : Profile f) (d : ShortTest φ) (i) :
    (∫ v, f v * dx i φ v) = -∫ v, dx i f v * φ v :=
  ibp i s.diff d.d s.rap.growth (s.rap_dx i).growth d.r (d.r₁ i)

end KacLandau
end
