import KacLandau.SDEJointGridLaw

/-! # Identifying the law with the independent scalar Wiener product -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Terminal Terminal.Noise

namespace ArrayLaw

variable {n : ℕ} {Y : Channel n → ℝ≥0 → Ω → ℝ} {F : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

def reference (n : ℕ) : Filtration (Ω := Aux n) ℝ≥0 inferInstance :=
  ⟨past n,fun _ _ l => past_mono l,past_le⟩

theorem reference_law (n : ℕ) :
    IncrementsLaw (driver Wiener.version) (reference n) (ν n) := by
  refine ⟨fun c t => ?_,fun c => (driver_brownian Wiener.brownian c).eval_zero_ae_eq_zero,
    fun s t l => ?_,fun s t l => ?_⟩
  · have m := (elapsed_meas t (c,t)).stronglyMeasurable
    simpa only [elapsed,min_self] using! m
  · have a := (Wiener.paths n).comp (fun _ (x : ℝ≥0 → ℝ) => x t - x s)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))
    have m (c : Channel n) := (at_meas c t).sub (at_meas c s)
    refine ⟨(Measurable.of_eval m).aemeasurable,?_⟩
    refine (a.map_fun_eq_pi_map (fun c => (m c).aemeasurable)).trans ?_
    congr 1
    funext c
    have h : nndist (t:ℝ) (s:ℝ) = t-s := by
      ext
      rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from l)),
        NNReal.coe_sub l]
    exact ((driver_brownian Wiener.brownian c).hasLaw_sub t s).map_eq.trans
      (congrArg (gaussianReal 0) h)
  · have k (c : Channel n) :
        Measurable[future n s] (fun q => driver Wiener.version c t q - driver Wiener.version c s q) := by
      simpa only [remaining,elapsed,min_eq_right l] using! remaining_meas s (c,t)
    have m : Measurable[future n s] (delta (driver Wiener.version) s t) := by
      let _ : MeasurableSpace (Aux n) := future n s
      exact Measurable.of_eval k
    exact indep_of_indep_of_le_right (Noise.split n s) m.comap_le

namespace IncrementsLaw
variable (a : IncrementsLaw Y F μ)
include a

theorem reference_map {E : Type*} [MeasurableSpace E]
    (f : (ℝ≥0 → Channel n → ℝ) → E) (m : Measurable f) :
    μ.map (f ∘ view Y) = (ν n).map (f ∘ view (driver Wiener.version)) := by
  rw [← Measure.map_map m a.view_meas,← Measure.map_map m (reference_law n).view_meas,
    a.law_eq (reference_law n)]

theorem brownian (v : ∀ᵐ q ∂μ, ∀ c, Continuous (fun t => Y c t q)) (c : Channel n) :
    IsBrownianReal (Y c) μ := by
  refine ⟨⟨fun I => ?_⟩,v.mono (fun _ h => h c)⟩
  let f (x : ℝ≥0 → Channel n → ℝ) := I.restrict (fun t => x t c)
  have g : Measurable f := Measurable.of_eval fun i =>
    (measurable_pi_apply c).comp (measurable_pi_apply i.val)
  exact ⟨(g.comp a.view_meas).aemeasurable,
    (a.reference_map f g).trans ((driver_brownian Wiener.brownian c).hasLaw I).map_eq⟩

theorem independent : iIndepFun (fun c q t => Y c t q) μ := by
  let f (x : ℝ≥0 → Channel n → ℝ) (c : Channel n) (t : ℝ≥0) := x t c
  have h (c) : Measurable (fun x => f x c) := Measurable.of_eval fun t =>
    (measurable_pi_apply c).comp (measurable_pi_apply t)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun c => ((h c).comp a.view_meas).aemeasurable)).mpr
  refine (a.reference_map f (Measurable.of_eval h)).trans ?_
  have b := (Wiener.paths n).map_fun_eq_pi_map (fun c =>
    ((h c).comp (reference_law n).view_meas).aemeasurable)
  refine b.trans (congrArg Measure.pi (funext fun c => ?_))
  exact (a.reference_map _ (h c)).symm

end IncrementsLaw

end ArrayLaw
end KacLandau.SDE.Driver
end
