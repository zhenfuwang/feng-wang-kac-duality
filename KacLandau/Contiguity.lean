import KacLandau.CubeTransfer
import KacLandau.Propagation

/-!
# From the two-particle defect to contiguity

The comparison is one-sided and applies to bounded tests of *all* N
coordinates. No symmetry assumption on the terminal test is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X]

/-- Contiguity of the joint laws to the product laws, in bounded-test form. -/
def Contiguous (P : ∀ n : ℕ, Measure (Fin n → X)) (μ : Measure X) : Prop :=
  ∀ w : ∀ n : ℕ, Test (Fin n → X),
    Tendsto (fun n => ∫ x, w n x ∂law n μ) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x, w n x ∂P n) atTop (𝓝 0)

/-- A convenient closed form of testing against a backward solution.
It passes to limits of the dual tests without having to select a jointly
measurable version of a backward density. -/
def DualAt {n : ℕ} (μ : Measure X) (D : (Fin n → X) → ℝ) (e d : ℝ) : Prop :=
  ∀ A : ℝ → ℝ, Continuous A →
    (∀ w : Test (Fin n → X), |∫ x, D x * w x ∂law n μ| ≤ A (∫ x, w x ∂law n μ)) →
    |d| ≤ A e

theorem dualAt_of_test {n : ℕ} (μ : Measure X) (D : (Fin n → X) → ℝ)
    (w : Test (Fin n → X)) :
    DualAt μ D (∫ x, w x ∂law n μ) (∫ x, D x * w x ∂law n μ) :=
  fun _ _ h => h w

theorem dualAt_of_limit {n : ℕ} {μ : Measure X} {D : (Fin n → X) → ℝ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {e d : ℝ} (w : ι → Test (Fin n → X))
    (he : Tendsto (fun i => ∫ x, w i x ∂law n μ) l (𝓝 e))
    (hd : Tendsto (fun i => ∫ x, D x * w i x ∂law n μ) l (𝓝 d)) :
    DualAt μ D e d := fun _ hc h => le_of_tendsto_of_tendsto'
      hd.abs (hc.continuousAt.tendsto.comp he) (fun i => h (w i))

/-- A solution of the backward test problem against the evolving product law. -/
structure DualTrace (T : ℝ) (μ : ℝ → Measure X) (V : ℝ → X × X → ℝ)
    (u : ℝ → X → ℝ) {n : ℕ} (P : Measure (Fin n → X)) (w : Test (Fin n → X))
    (E : ℝ → ℝ) : Prop where
  initial : E 0 = ∫ x, w x ∂P
  terminal : E T = ∫ x, w x ∂law n (μ T)
  cont : ContinuousOn E (Icc 0 T)
  pos : ∀ t ∈ Icc 0 T, 0 ≤ E t
  diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t
  dual : ∀ᵐ t, t ∈ Ioo 0 T → DualAt (μ t) (defect (V t) (u t) (n := n)) (E t) (deriv E t)

/-- The estimates preceding this theorem are purely probabilistic and scalar.
This is the interface between them and the equation. -/
theorem contiguous_of_dual {T : ℝ} (hT : 0 ≤ T) {μ : ℝ → Measure X}
    [∀ t, IsProbabilityMeasure (μ t)] {V : ℝ → X × X → ℝ} {u : ℝ → X → ℝ}
    {P : ∀ n : ℕ, Measure (Fin n → X)} {B : ℝ → ℝ}
    (hb : IntegrableOn B (Ioo 0 T))
    (hc : ∀ᵐ t, t ∈ Ioo 0 T → Control (μ t) (V t) (u t) (B t))
    (hd : ∀ n (w : Test (Fin n → X)), ∃ E, DualTrace T μ V u (P n) w E) :
    Contiguous P (μ T) := by
  intro w hw
  choose E h using fun n => hd n (w n)
  have q : Backward 0 T B E := by
    refine ⟨hT,hb,fun n => (h n).cont,fun n => (h n).pos,fun n => ⟨0,fun t ht _ => (h n).diff t ht⟩,?_,?_⟩
    · intro n
      filter_upwards [hc,(h n).dual] with t ht hd' ti
      exact hd' ti (fun _ => 64 * B t) continuous_const (ht ti).crude
    · filter_upwards [hc,ae_all_iff.mpr (fun n => (h n).dual)] with t ht hd' ti
      refine ⟨_,(ht ti).remainder_lim,?_⟩
      intro n p hp
      exact hd' n ti
        (fun v => 16 * p * (B t * (v + (1/4:ℝ)^p) + Control.remainder (μ t) (V t) (u t) n))
        (by fun_prop) (fun z => (ht ti).test_le z hp)
  have v := q.propagate (hw.congr (fun n => (h n).terminal.symm))
  exact v.congr (fun n => (h n).initial)

end KacLandau
end
