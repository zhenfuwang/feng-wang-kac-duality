import KacLandau.SDEDriverIncrements

/-! # Conditional centering of the completed channel process -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

theorem inner_one (x : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ (1:ℝ),x⟫ = ∫ q, x q ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with q h
  rw [h,Real.inner_apply]
  simp

theorem lift_one : Pulse.lift (n := n) μ (Lp.const 2 μ (1:ℝ)) =
    Lp.const 2 (source n μ) (1:ℝ) := by
  have q : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  have e : (Pulse.lift (n := n) μ (Lp.const 2 μ (1:ℝ)) : Source n Ω → ℝ) =ᵐ[source n μ]
      (fun w => (Lp.const 2 μ (1:ℝ)) w.1) :=
    Lp.coeFn_compMeasurePreserving _ measurePreserving_fst
  apply Lp.ext
  filter_upwards [e,q.quasiMeasurePreserving.tendsto_ae.eventually (Lp.coeFn_const 2 μ (1:ℝ)),
    Lp.coeFn_const 2 (source n μ) (1:ℝ)] with w a b c
  exact (a.trans b).trans c.symm

theorem gain_centered (A : MartingaleSystem γ X m μ)
    (a : Elementary n (Past X m)) : ⟪Lp.const 2 μ (1:ℝ),A.target a⟫ = 0 := by
  rw [inner_one,target,integral_congr_ae (A.gain_mem a).coeFn_toLp,
    Elementary.gain,integral_indicator a.meas]
  have h := A.mart a.smooth a.support
  rw [integral_sub' (h.integrable _).integrableOn (h.integrable _).integrableOn,
    h.setIntegral_eq a.st a.before,sub_self]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem centered (x : NoiseSpace n μ) :
    (∫ q, L.completed I x q ∂source n μ) = 0 := by
  have w := closed_orthogonal (I.graph x) (u := 0) (v := Lp.const 2 μ (1:ℝ))
    (fun a => by rw [inner_zero_left,zero_add,gain_centered])
  rw [inner_zero_left,zero_add] at w
  rw [← inner_one,← lift_one,completed_apply,inner_add_right,LinearIsometry.inner_map_map,
    w,L.orthogonal,add_zero]

theorem conditional_mean (c : Channel n) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    (∫ q in Prod.fst ⁻¹' B, L.candidate I c t q - L.candidate I c s q ∂source n μ) = 0 := by
  have a : MeasurableSet (Prod.fst ⁻¹' B : Set (Source n Ω)) :=
    measurable_fst ((Past X m).le s _ b)
  refine Eq.trans ?_ (L.centered I (bar c s t ((Past X m).le s _ b)))
  rw [L.interval_locality I c l b,← integral_indicator a]
  apply integral_congr_ae
  filter_upwards [cut_ae a (L.candidate I c t - L.candidate I c s),
    Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s)] with q e h
  rw [e]
  by_cases v : q ∈ Prod.fst ⁻¹' B
  · rw [indicator_of_mem v,indicator_of_mem v,h,Pi.sub_apply]
  · rw [indicator_of_notMem v,indicator_of_notMem v]

theorem second_moment (c : Channel n) (l : s ≤ t) :
    (∫ q, (L.candidate I c t q - L.candidate I c s q)^2 ∂source n μ) =
    (t:ℝ) - s := by
  have a := L.conditional_covariance I c c l (B := univ) MeasurableSet.univ
  simpa [sq,unitDir,EuclideanSpace.inner_single_left] using a

theorem difference_meas (c : Channel n) (s t : ℝ≥0) :
    Measurable (fun q => L.candidate I c t q - L.candidate I c s q) :=
  (Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable

theorem path_zero (c : Channel n) :
    ∀ᵐ q ∂source n μ, L.candidate I c 0 q = 0 := by
  have h : (rectPulse c 0 (MeasurableSet.univ (α := Ω))).H μ = 0 := by
    apply Lp.ext
    refine (((rectPulse c 0 (MeasurableSet.univ (α := Ω))).vector_mem μ).coeFn_toLp).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    simp [Pulse.vector,Pulse.cell,rectPulse]
    exact EventuallyEq.rfl
  rw [candidate,h,map_zero]
  exact Lp.coeFn_zero _ _ _

end WienerIntegral
end KacLandau.SDE.Driver
end
