import KacLandau.SDEMeshApproximation

/-! # Convergence of the prescribed stochastic sums for compact tests -/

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


variable {C : ℝ} {W : Channel n → ℝ≥0 → Source n Ω → ℝ}

theorem sum_modification (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (f : Config n → ℝ) (t : ℝ) (k : ℕ) :
    stochasticSum γ (liftPath X) W f t k =ᵐ[source n μ]
      stochasticSum γ (liftPath X) (L.channels I) f t k := by
  have a (i : Fin (k+1) × Channel n) :
      increment W i.2 (SDE.mesh k t i.1) (SDE.mesh k t (i.1.val+1)) =ᵐ[source n μ]
      increment (L.channels I) i.2 (SDE.mesh k t i.1) (SDE.mesh k t (i.1.val+1)) :=
    (e _ _).sub (e _ _)
  filter_upwards [ae_all_iff.mpr a] with q h
  exact sum_congr rfl (fun i _ => congrArg (_ * ·) (h i))

/-- No assumption on the convergence of stochastic sums is used.
The same proof works for any fixed-time modification of the channels. -/
theorem compact_limit (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) :
    let Z := stochasticSum γ (liftPath X) W f t
    let U := compensated γ (liftPath X) f t
    TendstoInMeasure (source n μ) Z atTop U ∧
    ∀ p : ENNReal, p ≤ 2 → Tendsto (fun k => eLpNorm (Z k - U) p (source n μ)) atTop (𝓝 0) := by
  have g := L.gain_steps I H lo hi d j t
  have a := L.gain_process I d j t
  have r := H.approximation (row_meas γ d) (row_mem lo hi d j) A.cont m
    (fun k => L.gain_mem I (g k)) (L.gain_mem I a)
  choose v b c using g
  obtain ⟨w,y,z⟩ := a
  let R := fun k => L.completed I (v k)
  let S := L.completed I w
  have h : Tendsto R atTop (𝓝 S) :=
    (L.completed I).continuous.continuousAt.tendsto.comp (input_limit b y r)
  have q (k) : (R k : Source n Ω → ℝ) =ᵐ[source n μ]
      stochasticSum γ (liftPath X) W f t k :=
    (c k).trans (L.sum_modification I e f t k).symm
  refine ⟨(tendstoInMeasure_of_tendsto_Lp h).congr q z,?_⟩
  intro p hp
  have i := (Lp.tendsto_Lp_iff_tendsto_eLpNorm R _ (Lp.memLp S)).mp
    (by simpa using h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds i
    (fun _ => bot_le) (fun k => ?_)
  rw [← eLpNorm_congr_ae ((q k).sub z)]
  exact eLpNorm_le_eLpNorm_of_exponent_le hp ((Lp.memLp (R k)).sub (Lp.memLp S)).1

theorem compact_formula (H : Capped X μ C) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ c t, W c t =ᵐ[source n μ] L.candidate I c t)
    (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) :
    Tendsto (fun k => ∫⁻ q, ‖stochasticSum γ (liftPath X) W f t k q -
      compensated γ (liftPath X) f t q‖ₑ ∂source n μ) atTop (𝓝 0) := by
  simpa only [eLpNorm_one_eq_lintegral_enorm,Pi.sub_apply] using
    (L.compact_limit I H lo hi e d j t).2 1 (by norm_num)

end WienerIntegral
end KacLandau.SDE.Driver
end
