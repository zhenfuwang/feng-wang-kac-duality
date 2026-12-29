import KacLandau.SDEBrownian
import KacLandau.SDEGenerator
import Mathlib.Probability.Independence.Integration

/-!
# The stochastic term in Itô's formula

We use left endpoint sums on uniform partitions. Each term is centered by
independence of the next Brownian increment from the current configuration.
The L¹ formulation makes explicit which version of Itô's formula is the
input to the stochastic argument in §1.2.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace KacLandau.SDE

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def integrand (γ : ℝ) (φ : Config n → ℝ) (c : Channel n) (x : Config n) :=
  fderiv ℝ φ x (noise γ x c.1.1 c.2)

theorem integrand_measurable (γ : ℝ) {φ : Config n → ℝ} (d : ContDiff ℝ 2 φ)
    (c : Channel n) : Measurable (integrand γ φ c) := by
  have m (a : Axis) : Measurable (fun z => column γ z a) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (fun i => sigma_meas γ i a))
  have h : Measurable (fun x : Config n => noise γ x c.1.1 c.2) := by
    have s : Measurable (fun x : Config n => x c.1.1.1 - x c.1.1.2) := by fun_prop
    exact ((kick c.1.1.1 c.1.1.2).continuous.measurable.comp ((m c.2).comp s)).const_smul
      (√(2 / (n:ℝ)))
  have e : Continuous (fun p : (Config n →L[ℝ] ℝ) × Config n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact e.measurable.comp ((d.continuous_fderiv (by decide)).measurable.prodMk h)

def increment (W : Channel n → ℝ≥0 → Ω → ℝ) (c : Channel n) (s t : ℝ) :=
  W c t.toNNReal - W c s.toNNReal

def mesh (m : ℕ) (t : ℝ) (k : ℕ) := (k:ℝ) * t / ((m:ℝ) + 1)

def stochasticSum (γ : ℝ) (V : ℝ → Ω → Config n) (W : Channel n → ℝ≥0 → Ω → ℝ)
    (φ : Config n → ℝ) (t : ℝ) (m : ℕ) (ω : Ω) :=
  ∑ r : Fin (m+1) × Channel n,
    integrand γ φ r.2 (V (mesh m t r.1) ω) *
      increment W r.2 (mesh m t r.1) (mesh m t (r.1.val + 1)) ω

def compensated (γ : ℝ) (V : ℝ → Ω → Config n) (φ : Config n → ℝ) (t : ℝ) (ω : Ω) :=
  φ (V t ω) - φ (V 0 ω) - ∫ s in Ioc 0 t, generator γ n φ (V s ω)

/-- Hypotheses for applying the L¹ Itô formula to compact C² tests. The
stochastic integral is specified by its left sums. The assumptions concern
the process, with no equation on its one-time laws. -/
structure ItoExpansion (γ T : ℝ) (V : ℝ → Ω → Config n)
    (W : Channel n → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ c, IsBrownianReal (W c) P
  independent : iIndepFun (fun c ω t => W c t ω) P
  adapted : ∀ c s t, 0 ≤ s → s ≤ t → t ≤ T → IndepFun (V s) (increment W c s t) P
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Icc 0 T)
  measurable : ∀ t ∈ Icc 0 T, AEMeasurable (V t) P
  coefficient : ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ c s, s ∈ Icc 0 T → Integrable (integrand γ φ c ∘ V s) P
  drift : ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∀ t ∈ Icc 0 T, Integrable (fun p : ℝ × Ω => generator γ n φ (V p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod P)
  formula : ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ Icc 0 T,
    Tendsto (fun m => ∫⁻ ω, ‖stochasticSum γ V W φ t m ω - compensated γ V φ t ω‖ₑ ∂P)
      atTop (𝓝 0)

variable {γ T t : ℝ} {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} {φ : Config n → ℝ}

theorem mesh_bounds (m : ℕ) (k : Fin (m+1)) (ht : t ∈ Icc 0 T) :
    0 ≤ mesh m t k ∧ mesh m t k ≤ mesh m t (k.val + 1) ∧ mesh m t (k.val + 1) ≤ T := by
  have p := ht.1
  have l : ((k.val:ℝ) + 1) ≤ (m:ℝ) + 1 := by exact_mod_cast k.isLt
  unfold mesh
  push_cast
  refine ⟨by positivity,by gcongr; linarith,le_trans ?_ ht.2⟩
  rw [div_le_iff₀ (by positivity),mul_comm t]
  gcongr

namespace ItoExpansion

variable (h : ItoExpansion γ T V W P) (d : ContDiff ℝ 2 φ)
  (k : HasCompactSupport φ) (ht : t ∈ Icc 0 T)

include h d k ht in
theorem centered_sum (m : ℕ) :
    Integrable (stochasticSum γ V W φ t m) P ∧
    ∫ ω, stochasticSum γ V W φ t m ω ∂P = 0 := by
  let f (r : Fin (m+1) × Channel n) :=
    (integrand γ φ r.2 ∘ V (mesh m t r.1)) *
      increment W r.2 (mesh m t r.1) (mesh m t (r.1.val + 1))
  have a (r) : Integrable (f r) P ∧ ∫ ω, f r ω ∂P = 0 := by
    obtain ⟨s,u,v⟩ := mesh_bounds m r.1 ht
    have e := (h.adapted r.2 _ _ s u v).comp (integrand_measurable γ d r.2) measurable_id
    have i := h.coefficient φ d k r.2 _ ⟨s,u.trans v⟩
    have b := h.brownian r.2
    have j : Integrable (increment W r.2 (mesh m t r.1) (mesh m t (r.1.val + 1))) P :=
      (b.integrable_eval _).sub (b.integrable_eval _)
    refine ⟨e.integrable_mul i j,?_⟩
    have z : ∫ ω, increment W r.2 (mesh m t r.1) (mesh m t (r.1.val + 1)) ω ∂P = 0 := by
      unfold increment
      rw [integral_sub' (b.integrable_eval _) (b.integrable_eval _),
        b.integral_eval,b.integral_eval,sub_zero]
    exact (e.integral_mul_eq_mul_integral i.aestronglyMeasurable j.aestronglyMeasurable).trans
      (mul_eq_zero_of_right _ z)
  have i (r) (_ : r ∈ Finset.univ) := (a r).1
  refine ⟨integrable_finsetSum _ i,?_⟩
  change (∫ ω, ∑ r, f r ω ∂P) = 0
  rw [integral_finsetSum _ i]
  exact Finset.sum_eq_zero fun r _ => (a r).2

end ItoExpansion
end KacLandau.SDE
end
