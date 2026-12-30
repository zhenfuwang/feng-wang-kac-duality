import KacLandau.SDEJointPatch

/-! # Sample continuity of the completed channels for the constructed solution -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace WienerIntegral
open Terminal Terminal.Noise

variable {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
    {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem before_pulse (c : Channel n) (l : s ≤ t) :
    let a := (rectPulse c t (MeasurableSet.univ (α := Ω))).H μ
    let b := (rectPulse c s (MeasurableSet.univ (α := Ω))).H μ
    before I.integral s a = I.integral b ∧ before L.J s (I.residual a) = L.J (I.residual b) := by
  dsimp only
  rw [before_apply,before_apply,← commute_after I
    (show MeasurableSet[Past X m s] (univ : Set Ω) from MeasurableSet.univ),
    after_bar c l,bar,map_sub,map_sub,map_sub,sub_sub_cancel,sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem local_version (c : Channel n) (T : ℝ≥0) :
    ∃ V : ℝ≥0 → Source n Ω → ℝ, (∀ᵐ q ∂source n μ, Continuous (fun t => V t q)) ∧
    ∀ t ≤ T, V t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ) := by
  let a := rectPulse c T (MeasurableSet.univ (α := Ω))
  obtain ⟨Y,y,u⟩ := (observed I (a.H μ)).1
  obtain ⟨Z,z,v⟩ := (auxiliary L (L.residual_supported I a)).1
  have q : MeasurePreserving Prod.fst (source n μ) μ := measurePreserving_fst
  refine ⟨fun t w => Y t w.1 + Z t w,?_,fun t h => ?_⟩
  · filter_upwards [q.quasiMeasurePreserving.tendsto_ae.eventually y,z] with w b d
    exact b.add d
  · let x := (rectPulse c t (MeasurableSet.univ (α := Ω))).H μ
    have m := u t
    have k := v t
    dsimp only at m k
    rw [show before I.integral t (a.H μ) = I.integral x from (L.before_pulse I c h).1] at m
    rw [show before L.J t (I.residual (a.H μ)) = L.J (I.residual x) from
      (L.before_pulse I c h).2] at k
    have e : (Pulse.lift (n := n) μ (I.integral x) : Source n Ω → ℝ) =ᵐ[source n μ]
        (fun w => I.integral x w.1) := Lp.coeFn_compMeasurePreserving _ measurePreserving_fst
    filter_upwards [q.quasiMeasurePreserving.tendsto_ae.eventually m,k,e,
      Lp.coeFn_add (Pulse.lift μ (I.integral x)) (L.J (I.residual x))] with w r b d f
    exact (congrArg₂ (· + ·) (r.trans d.symm) b).trans f.symm

/-- One simultaneously chosen family, measurable at each time and continuous on every path. -/
theorem continuous_modification :
    ∃ Y : Channel n → ℝ≥0 → Source n Ω → ℝ,
      (∀ c t, Measurable (Y c t)) ∧
      (∀ c t, Y c t =ᵐ[source n μ] (L.candidate I c t : Source n Ω → ℝ)) ∧
      (∀ q c, Continuous (fun t => Y c t q)) := by
  choose Y y e p using fun c => regularize (patch (fun k => L.local_version I c k))
    (fun t => (Lp.stronglyMeasurable _).measurable)
  exact ⟨Y,y,e,fun q c => p c q⟩

end WienerIntegral
end KacLandau.SDE.Driver
end
