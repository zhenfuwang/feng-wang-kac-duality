import KacLandau.SDEDriverDense

/-!
# Filling the invisible noise directions with independent Wiener noise

The unconstrained pulse integrals below are ordinary Wiener integrals
conditional on the entire original sample. Their Brownian factor lives
on a separate product space. Orthogonality and the density of pulses give
a single isometric integral on the resulting enlarged probability space.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ}

theorem closed_orthogonal {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] {ι : Type*} {H : ι → E} {K : ι → F}
    {x : E} {y : F} (h : (x,y) ∈ (Submodule.span ℝ
      (range (fun i => (H i,K i)))).topologicalClosure)
    {u : E} {v : F} (z : ∀ i, ⟪u,H i⟫ + ⟪v,K i⟫ = 0) :
    ⟪u,x⟫ + ⟪v,y⟫ = 0 := by
  let S := Submodule.span ℝ (range (fun i => (H i,K i)))
  have e : EqOn (fun w : E × F => ⟪u,w.1⟫ + ⟪v,w.2⟫) (fun _ => 0) (S : Set (E × F)) := by
    intro w hw
    change w ∈ Submodule.span ℝ _ at hw
    change ⟪u,w.1⟫ + ⟪v,w.2⟫ = 0
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact z i
    | zero => simp
    | add _ _ _ _ p q =>
      simp only [Prod.fst_add,Prod.snd_add,inner_add_right]
      linarith only [p,q]
    | smul _ _ _ p => simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,
        ← mul_add,p,mul_zero]
  exact e.closure (by fun_prop) continuous_const h

structure WienerIntegral (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] where
  J : NoiseSpace n μ →L[ℝ] Lp ℝ 2 (source n μ)
  R : NoiseSpace n μ →L[ℝ] NoiseSpace n μ
  pulse : ∀ a : Pulse n Ω, J (a.H μ) = a.K μ ∧ R (a.H μ) = 0
  covariance : ∀ x y, ⟪J x,J y⟫ + ⟪R x,R y⟫ = ⟪x,y⟫
  project : ∀ x, R (R x) = R x
  vanish : ∀ x, J (R x) = 0
  graph : ∀ x, (x-R x,J x) ∈ (Submodule.span ℝ
    (range (fun a : Pulse n Ω => (a.H μ,a.K μ)))).topologicalClosure

theorem exists_wiener_integral (n : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Nonempty (WienerIntegral n μ) := by
  obtain ⟨J,R,e,g,p,v,j⟩ := split_isometry (Pulse.gram (n := n) μ)
  exact ⟨J,R,e,g,p,v,j⟩

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

theorem orthogonal (x : Lp ℝ 2 μ) (y : NoiseSpace n μ) :
    ⟪Pulse.lift μ x,L.J y⟫ = 0 := by
  have z := closed_orthogonal (L.graph y) (u := 0) (v := Pulse.lift μ x)
    (fun a => by rw [inner_zero_left,zero_add,Pulse.lift_orthogonal])
  simpa using z

theorem remainder (y : NoiseSpace n μ) (a : Pulse n Ω) : ⟪L.R y,a.H μ⟫ = 0 := by
  have h := L.covariance (L.R y) (a.H μ)
  rw [L.vanish,(L.pulse a).2,inner_zero_left,inner_zero_right,add_zero] at h
  exact h.symm

theorem residual_supported (a : Pulse n Ω) : L.R (I.residual (a.H μ)) = 0 := by
  let x := a.H μ
  let y := L.R (I.residual x)
  have z : ⟪y,x - I.residual x⟫ = 0 := by
    have w := closed_orthogonal (I.graph x) (u := y) (v := 0)
      (fun b => by rw [inner_zero_left,add_zero]
                   exact pulse_orthogonal A (L.remainder _) b)
    simpa using w
  have r : ⟪y,x⟫ = 0 := L.remainder _ _
  rw [inner_sub_right,r,zero_sub,neg_eq_zero] at z
  have e := L.covariance y (I.residual x)
  rw [z] at e
  unfold y at e
  rw [L.project,L.vanish,inner_zero_left,zero_add,inner_self_eq_zero] at e
  exact e

/-- The observed integral and an independent Wiener integral on the orthogonal
complement. The same operator gives the increments of every compensated test. -/
def completed : NoiseSpace n μ →L[ℝ] Lp ℝ 2 (source n μ) :=
  (Pulse.lift μ).toContinuousLinearMap.comp I.integral + L.J.comp I.residual

theorem completed_apply (x : NoiseSpace n μ) :
    L.completed I x = Pulse.lift μ (I.integral x) + L.J (I.residual x) := rfl

theorem representation (a : Elementary n (Filtration.natural X m)) :
    L.completed I (A.source a) = Pulse.lift μ (A.target a) := by
  rw [completed_apply,(I.elementary a).1,(I.elementary a).2,map_zero,add_zero]

theorem completed_isometry (a : Pulse n Ω) (x : NoiseSpace n μ) :
    ⟪L.completed I (a.H μ),L.completed I x⟫ = ⟪a.H μ,x⟫ := by
  rw [completed_apply,completed_apply,inner_add_left,inner_add_right,inner_add_right,
    L.orthogonal,real_inner_comm (Pulse.lift μ (I.integral x)) (L.J (I.residual (a.H μ))),L.orthogonal,
    add_zero,zero_add,LinearIsometry.inner_map_map]
  have h := L.covariance (I.residual (a.H μ)) (I.residual x)
  rw [L.residual_supported I,inner_zero_left,add_zero] at h
  rw [h,I.covariance]

theorem completed_covariance (a b : Pulse n Ω) :
    ⟪L.completed I (a.H μ),L.completed I (b.H μ)⟫ =
    μ.real (a.B ∩ b.B) * (min (a.t:ℝ) (b.t:ℝ) * ⟪unitDir a.c,unitDir b.c⟫) :=
  (L.completed_isometry I a _).trans (Pulse.gram_vector μ a b)

end WienerIntegral
end KacLandau.SDE.Driver
end
