import KacLandau.Density
import Mathlib.Logic.Equiv.Fintype

/-! # Marginal densities and exchangeability -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {n k : ℕ}

def Test.ofSet {s : Set X} (hs : MeasurableSet s) : Test X where
  val := s.indicator 1
  meas := measurable_const.indicator hs
  bound x := by by_cases h : x ∈ s <;> simp [h]

theorem mp_of_test {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : X → Y} (hr : Measurable r)
    (h : ∀ w : Test Y, ∫ x, w (r x) ∂μ = ∫ y, w y ∂ν) :
    MeasurePreserving r μ ν := by
  refine ⟨hr,Measure.ext fun s hs => ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map r).real s = ν.real s
  erw [← integral_indicator_one hs,← integral_indicator_one hs,integral_map (μ := μ) hr.aemeasurable
    (Test.ofSet hs).meas.aestronglyMeasurable]
  exact h (Test.ofSet hs)

/-- Invariance under all relabellings of the particles. -/
def Exchangeable (P : Measure (Fin n → X)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → X => x ∘ σ) P P

theorem perm_extends {e g : Fin k → Fin n} (he : Function.Injective e)
    (hg : Function.Injective g) : ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (e i) = g i := by
  classical
  let f := (Equiv.ofInjective e he).symm.trans (Equiv.ofInjective g hg)
  refine ⟨f.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f _ (Set.mem_range_self i)]
  simp [f]

theorem Exchangeable.project {P : Measure (Fin n → X)} (h : Exchangeable P)
    {e g : Fin k → Fin n} (he : Function.Injective e) (hg : Function.Injective g)
    {Q : Measure (Fin k → X)} (hp : MeasurePreserving (fun x => x ∘ e) P Q) :
    MeasurePreserving (fun x => x ∘ g) P Q := by
  obtain ⟨σ,hs⟩ := perm_extends he hg
  have eq : (fun x : Fin n → X => x ∘ g) = (fun x : Fin n → X => x ∘ e) ∘
      (fun x : Fin n → X => x ∘ σ) := by
    funext x i
    simp [hs]
  rw [eq]
  exact hp.comp (h σ)

namespace PDF
variable {A : Type*} [MeasureSpace A] [SigmaFinite (volume : Measure A)]

def splitAt (h : k ≤ n) :
    (Fin n → A) ≃ᵐ (Fin k → A) × (Fin (n-k) → A) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => A)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi _)

theorem split_mp (h : k ≤ n) : MeasurePreserving (splitAt (A := A) h) volume volume :=
  ((measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure A))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))).symm).trans
    (measurePreserving_sumPiEquivProdPi _)

omit [SigmaFinite (volume : Measure A)] in
theorem split_first (h : k ≤ n) (x : Fin n → A) :
    (splitAt h x).1 = x ∘ Fin.castLE h := rfl

/-- Integrate the last n-k velocities against ordinary product volume. -/
def first (P : PDF (Fin n → A)) (h : k ≤ n) : PDF (Fin k → A) where
  val x := ∫ y, P ((splitAt h).symm (x,y))
  meas := (P.meas.comp (splitAt h).symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
  nonneg _ := integral_nonneg fun _ => P.nonneg _
  int := ((split_mp h).symm.integrable_comp_of_integrable P.int).integral_prod_left
  mass := by
    have e := (split_mp (A := A) h).symm
    exact (integral_prod _ (e.integrable_comp_of_integrable P.int)).symm.trans
      ((e.integral_comp' P.val).trans P.mass)

theorem mp_first (P : PDF (Fin n → A)) (h : k ≤ n) :
    MeasurePreserving (fun x : Fin n → A => x ∘ Fin.castLE h) P.prob (P.first h).prob := by
  have r : Measurable (fun x : Fin n → A => x ∘ Fin.castLE h) :=
    Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)
  apply mp_of_test r
  intro w
  rw [P.expect,(P.first h).expect]
  have e := (split_mp (A := A) h).symm
  have t : Integrable (fun x => P x * w (x ∘ Fin.castLE h)) := (w.comp r).mul P.int
  refine (mp_int e t).symm.trans ?_
  refine (integral_prod _ (e.integrable_comp_of_integrable t)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply, ← split_first, MeasurableEquiv.apply_symm_apply]
  exact integral_mul_const _ _

/-- The extension for n < k only supplies values outside the eventual tail
of the sequence. All marginal identities below are for k ≤ n. -/
def marginal (P : PDF (Fin n → A)) (f : PDF A) (k : ℕ) : PDF (Fin k → A) :=
  if h : k ≤ n then P.first h else f.tensor k

theorem mp_marginal (P : PDF (Fin n → A)) (f : PDF A) (h : k ≤ n) :
    MeasurePreserving (fun x : Fin n → A => x ∘ Fin.castLE h) P.prob
      (P.marginal f k).prob := by
  rw [marginal,dite_eq_left h]
  exact P.mp_first h

theorem block (P : PDF (Fin n → A)) (f : PDF A) (hs : Exchangeable P.prob)
    {e : Fin k → Fin n} (he : Function.Injective e) :
    MeasurePreserving (fun x => x ∘ e) P.prob (P.marginal f k).prob := by
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective e he
  exact hs.project (Fin.castLE_injective hk) he (P.mp_marginal f hk)

end PDF
end KacLandau
end
