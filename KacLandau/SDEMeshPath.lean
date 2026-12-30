import KacLandau.SDEMeshConstruction

/-! # Pathwise integrability of the uncut particle coefficients -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver
open MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)
local notation "ν" => (Measure.prod (volume : Measure ℝ) μ)
local notation "E" => EuclideanSpace ℝ (Channel n)


open Approx

theorem path_terms (A : MartingaleSystem γ X m μ)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (i : Fin n) (a : Axis) :
    ∀ᵐ q ∂source n μ, ∀ t : ℝ≥0,
      IntegrableOn (fun u : ℝ => (2 / (n:ℝ)) * ∑ j, drift γ
        (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a) (Ioc (0:ℝ) t) ∧
      IntegrableOn (fun u : ℝ => ‖particleRow γ (X u.toNNReal q.1) i a‖^2)
        (Ioc (0:ℝ) t) := by
  have y : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  let r (k : ℕ) := localized m i a 0 k
  have j (k N : ℕ) := ((A.drift (r k).smooth (r k).support N).prod_left_ae).and
    (A.bracket_int (r k).smooth (r k).support (r k).smooth (r k).support N).prod_left_ae
  filter_upwards [y.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_all_iff.mpr fun k => ae_all_iff.mpr (j k))] with q h
  intro t
  obtain ⟨k,b⟩ := (shell_eventually (X 0 q.1)).exists
  obtain ⟨N,v⟩ := exists_nat_gt t
  obtain ⟨d,e⟩ := h k N
  have z : Ioc (0:ℝ) t ⊆ Ioc (0:ℝ) ((N:ℝ≥0):ℝ) := Ioc_subset_Ioc le_rfl v.le
  constructor
  · refine IntegrableOn.mono_set (d.congr ?_) z
    filter_upwards with u
    simp only [r,localized,along,localized_drift,shell_along p,b,one_mul]
  refine IntegrableOn.mono_set (e.congr ?_) z
  filter_upwards with u
  simp only [r,localized,along,← inner_row,particleRow_cut,shell_along p,b,one_smul,
    real_inner_self_eq_norm_sq]

end WienerIntegral
end KacLandau.SDE.Driver
end
