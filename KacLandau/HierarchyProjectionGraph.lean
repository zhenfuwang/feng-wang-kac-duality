import KacLandau.HierarchyProjectionAdjoint

/-! # An adjoint estimate sufficient for the energy projection argument -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)

structure System.AdjointBound (D : System f T n) (l : LocalLimit γ T f a v n) where
  J : ℕ → ℝ → Config n → ℝ
  H : ℕ → ℝ → ℝ
  identities : ∀ j, (D.frames l j).Adjoint (J j) (H j)
  C : ℝ
  integrable : ∀ j, IntegrableOn (fun t => normSq (f t).prob (J j t)) (Ioc (D.δ j) T)
  uniform : ∀ j, (∫ t in Ioc (D.δ j) T, normSq (f t).prob (J j t)) ≤ C

theorem root_square {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    (a : Integrable F μ) (p : ∀ x, 0 ≤ F x) :
    MemLp (fun x => √(F x)) 2 μ := by
  refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable a.aestronglyMeasurable)).mpr ?_
  simp only [Real.sq_sqrt (p _)]
  exact a

theorem weighted_loss {X : Type} [MeasurableSpace X] {μ : Measure X} {F G L : X → ℝ}
    (a : Integrable F μ) (p : ∀ x, 0 ≤ F x) (b : Integrable G μ) (q : ∀ x, 0 ≤ G x)
    (m : AEStronglyMeasurable L μ) (z : ∀ x, 0 ≤ L x)
    (u : ∀ᵐ x ∂μ, L x ≤ √(F x) * √(G x)) :
    Integrable L μ ∧ (∫ x, L x ∂μ) ≤ √(∫ x, F x ∂μ) * √(∫ x, G x ∂μ) := by
  have r := root_square a p
  have s := root_square b q
  have k := r.integrable_mul s
  have i := k.mono_nonneg m (ae_of_all _ z) u
  refine ⟨i,(integral_mono_ae i k u).trans ((le_abs_self _).trans ?_)⟩
  simpa only [Real.sq_sqrt (p _),Real.sq_sqrt (q _),Pi.mul_apply] using Frame.pairing_bound r s

include e in
theorem Exhaustive.approximates (sp : Rows.Spatial f T v)
    (cap : Cap (times T) volume (lift f (v n)) A) (b : D.AdjointBound l) :
    D.Approximates l := by
  have k (j) : IntegrableOn (D.cost l j) (Ioc (D.δ j) T) ∧
      (∫ t in Ioc (D.δ j) T, D.cost l j t) ≤
      √b.C * √(∫ t in Ioc (D.δ j) T, D.error l j t) := by
    obtain ⟨i,r⟩ := weighted_loss (b.integrable j).integrable
      (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (e.error_control l sp cap j).1.integrable (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (b.identities j).meas (fun _ => le_max_left _ _) ((b.identities j).loss_bound sp)
    exact ⟨i,r.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (b.uniform j))
      (Real.sqrt_nonneg _))⟩
  refine ⟨e.nonsingular l,fun j => (k j).1,?_,e.dense l sp cap.slices⟩
  have y := (e.integrated_error l sp cap).sqrt.const_mul (√b.C)
  rw [Real.sqrt_zero,mul_zero] at y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun j => integral_nonneg fun _ => le_max_left _ _) (fun j => (k j).2)

theorem vanish_of_adjoint (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (loc : ∀ n, 0 < n → LocalLimit γ T f a v n)
    (adj : ∀ n, ∀ hn : 0 < n, ∃ D : System f T n,
      Nonempty (Exhaustive (positive_reference h mom) D) ∧ Nonempty (D.AdjointBound (loc n hn))) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  refine vanish_of_approximation h info mom tp sp cap loc fun n hn => ?_
  obtain ⟨d,⟨x⟩,⟨b⟩⟩ := adj n hn
  exact ⟨d,x.approximates _ sp (cap _) b⟩

end KacLandau.Hierarchy.Bridge
end
