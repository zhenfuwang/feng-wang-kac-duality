import KacLandau.SDEMeshArray
import KacLandau.SDEJointGrouping

/-! # Independent three-dimensional Brownian motions on the upper triangle -/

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

variable {Y : Channel n → ℝ≥0 → Source n Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem pair_upper {i j : Fin n} (h : i < j) (t : ℝ≥0) (q : Source n Ω) (a : Axis) :
    pairArray Y i j t q a = Y (⟨(i,j),(mem_edges _).mpr h⟩,a) t q := by
  change oriented _ i j a = _
  rw [oriented,ite_eq_left h,upperPart,dite_eq_left ((mem_edges _).mpr h)]

omit [MeasurableSpace Ω] in
theorem pair_diagonal (i : Fin n) (t : ℝ≥0) (q : Source n Ω) :
    pairArray Y i i t q = 0 := by
  ext a
  change oriented _ i i a = 0
  simp [oriented]

theorem pairs_independent (p : ∀ c t, Measurable (Y c t))
    (r : iIndepFun (fun c q t => Y c t q) (source n μ)) :
    iIndepFun (fun i : ↥(edges n) => fun q t => pairArray Y i.1.1 i.1.2 t q) (source n μ) := by
  let g (x : Axis → ℝ≥0 → ℝ) (t : ℝ≥0) : Velocity := WithLp.toLp 2 (fun a => x a t)
  have d : Measurable g := Measurable.of_eval fun t =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a =>
      (measurable_pi_apply t).comp (measurable_pi_apply a))
  have u := (ArrayLaw.grouped (fun c => Measurable.of_eval (p c)) r).comp (fun _ => g) (fun _ => d)
  refine u.congr fun i => Eventually.of_forall fun q => ?_
  ext t a
  exact (pair_upper ((mem_edges _).mp i.2) t q a).symm

omit [IsProbabilityMeasure μ] in
theorem pair_components {i j : Fin n} (h : i ≠ j)
    (r : ∀ c, IsBrownianReal (Y c) (source n μ))
    (g : iIndepFun (fun c q t => Y c t q) (source n μ)) :
    (∀ a, IsBrownianReal (fun t q => pairArray Y i j t q a) (source n μ)) ∧
    iIndepFun (fun a q t => pairArray Y i j t q a) (source n μ) := by
  have u {i j : Fin n} (k : i < j) :
      iIndepFun (fun a q t => pairArray Y i j t q a) (source n μ) := by
    simp only [pair_upper k]
    exact g.precomp (show Function.Injective
      (fun a : Axis => ((⟨(i,j),(mem_edges _).mpr k⟩ : ↥(edges n)),a)) from
      fun _ _ l => congrArg Prod.snd l)
  rcases lt_or_gt_of_ne h with k|k
  · exact ⟨fun a => by simp only [pair_upper k]; exact r _,u k⟩
  · have z (a : Axis) : (fun t q => pairArray Y i j t q a) =
        -Y (⟨(j,i),(mem_edges _).mpr k⟩,a) := by
      funext t q
      rw [array_skew Y j i]
      exact congrArg Neg.neg (pair_upper k t q a)
    refine ⟨fun a => by rw [z]; exact (r _).neg,?_⟩
    have d := (u k).comp (fun _ x => -x) (fun _ => measurable_id.neg)
    exact d.congr (fun a => Eventually.of_forall fun q => funext fun t => by
      change -(pairArray Y j i t q a) = pairArray Y i j t q a
      rw [array_skew Y j i]; rfl)

omit [IsProbabilityMeasure μ] in
theorem pair_adapted (a : ArrayLaw.IncrementsLaw Y (joint X m μ) (source n μ))
    (i j : Fin n) : StronglyAdapted (joint X m μ) (pairArray Y i j) := by
  intro t
  have k (c) := (a.adapted c t).measurable
  have d : Measurable[joint X m μ t] (pairArray Y i j t) := by
    let _ : MeasurableSpace (Source n Ω) := joint X m μ t
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun r => ?_)
    unfold oriented upperPart
    split_ifs <;> first | exact measurable_const | exact k _ | exact (k _).neg
  exact d.stronglyMeasurable

end WienerIntegral
end KacLandau.SDE.Driver
end
