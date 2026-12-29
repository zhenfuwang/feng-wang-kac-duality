import KacLandau.SDEDriverIntegrands

/-!
# The localized ordered particle integral for the constructed process

At every fixed horizon, the integral of the energy-localized ordered
coefficient equals the velocity increment minus its integrated drift. On
each sample path the energy localization is eventually identically one,
so the localized integral sequence stabilizes almost surely. This uses
the Hilbert-space integral, without assuming an Itô expansion.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MaxwellMolecules MartingaleSystem Approx
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0} {f : Config n → ℝ}

theorem shell_eventually (x : Config n) :
    ∀ᶠ k : ℕ in atTop, shellCut k x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (energy x))]
    with k h
  refine (shellBump k).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact h.trans (le_add_of_nonneg_right zero_le_one)

omit [MeasurableSpace Ω] in
theorem shell_along (p : ∀ q t, totals (X t q) = totals (X 0 q))
    (q : Ω) (t : ℝ≥0) (k : ℕ) : shellCut k (X t q) = shellCut k (X 0 q) := by
  have h : energy (X t q) = energy (X 0 q) := congrArg Prod.fst (p q t)
  exact congrArg (shellBump k) h

/-- Test integrands in ordered coordinates. The index pair is kept signed,
including at every collision diagonal. -/
theorem test_exposure (A : MartingaleSystem γ X m μ)
    (a : Elementary n (Past X m)) :
    (A.source a : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
      (Ioc (a.s:ℝ) a.t ×ˢ a.B).indicator (fun z =>
        testRow γ a.f (X z.1.toNNReal z.2)) := by
  simp_rw [testRow_eq]
  exact (A.exposure_mem a).coeFn_toLp

def localized (m : ∀ t, StronglyMeasurable (X t)) (i : Fin n) (a : Axis)
    (t : ℝ≥0) (k : ℕ) : Elementary n (Past X m) where
  s := 0
  t := t
  st := zero_le
  B := univ
  before := MeasurableSet.univ
  f := shellCut k * (coord (i,a) : Config n → ℝ)
  smooth := (shellCut_smooth _).mul (coord (i,a)).contDiff
  support := (shellCut_support k).mul_right

theorem ordered_coefficient (A : MartingaleSystem γ X m μ)
    (p : ∀ q t, totals (X t q) = totals (X 0 q)) (i : Fin n) (a : Axis)
    (t : ℝ≥0) (k : ℕ) :
    (A.source (localized m i a t k) : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
      (Ioc (0:ℝ) t ×ˢ (univ : Set Ω)).indicator (fun z =>
        shellCut k (X 0 z.2) • particleRow γ (X z.1.toNNReal z.2) i a) := by
  refine ((A.exposure_mem (localized m i a t k)).coeFn_toLp).trans ?_
  simp only [Elementary.exposure,Elementary.cell,localized,NNReal.coe_zero,
    particleRow_cut,shell_along p]
  exact EventuallyEq.rfl

theorem localized_drift (γ : ℝ) (i : Fin n) (a : Axis) (x : Config n) (k : ℕ) :
    generator γ n (shellCut k * (coord (i,a) : Config n → ℝ)) x =
    shellCut k x * ((2 / (n:ℝ)) * ∑ j, drift γ (x i - x j) a) := by
  rw [generator_eq_master,shellCut_mul γ k (coord (i,a)).contDiff,Pi.mul_apply,
    ← generator_eq_master,coordinate_generator]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

/-- The actual localized particle identity, including an arbitrary energy
cutoff and the factor 2/N in the drift. -/
theorem localized_particle (p : ∀ q t, totals (X t q) = totals (X 0 q))
    (i : Fin n) (a : Axis) (t : ℝ≥0) (k : ℕ) :
    ∀ᵐ q ∂source n μ, L.completed I (A.source (localized m i a t k)) q =
      shellCut k (X 0 q.1) * (X t q.1 i a - X 0 q.1 i a -
        ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
          (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a) := by
  let d := localized m i a t k
  filter_upwards [L.observable_increment I d.f d.smooth d.support (s := 0) (t := t) zero_le]
    with q e
  refine e.trans ?_
  simp only [d,localized,observableMartingale,potential,Pi.mul_apply,coord_apply,
    localized_drift,shell_along p,NNReal.coe_zero,Set.Ioc_self,setIntegral_empty,
    integral_const_mul]
  ring

/-- The unrestricted coefficient need not have a global second moment.
Both the coefficient and its integrated gain are obtained by a common
sequence of localizations that eventually agree exactly on each path. -/
theorem particle_integral (p : ∀ q t, totals (X t q) = totals (X 0 q))
    (i : Fin n) (a : Axis) (t : ℝ≥0) :
    ∃ V : ℕ → NoiseSpace n μ,
      (∀ k, (V k : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
        (Ioc (0:ℝ) t ×ˢ (univ : Set Ω)).indicator (fun z =>
          shellCut k (X 0 z.2) • (√(2 / (n:ℝ)) • ∑ j, ∑ r,
            sigma γ (X z.1.toNNReal z.2 i - X z.1.toNNReal z.2 j) a r •
              pairDirection i j r))) ∧
      (∀ᵐ q ∂source n μ, ∀ᶠ k in atTop, L.completed I (V k) q =
        X t q.1 i a - X 0 q.1 i a -
        ∫ u in Ioc (0:ℝ) t, (2 / (n:ℝ)) * ∑ j, drift γ
          (X u.toNNReal q.1 i - X u.toNNReal q.1 j) a) := by
  refine ⟨fun k => A.source (localized m i a t k),ordered_coefficient A p i a t,?_⟩
  filter_upwards [ae_all_iff.mpr (L.localized_particle I p i a t)] with q e
  filter_upwards [shell_eventually (X 0 q.1)] with k h
  rw [e,h,one_mul]

end WienerIntegral
end KacLandau.SDE.Driver
end
