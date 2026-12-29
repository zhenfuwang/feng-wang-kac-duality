import KacLandau.Contiguity

/-! # Backward comparison for terminal times depending on particle number -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X]

/-- Contiguity where even the one-particle reference law can depend on n. -/
def ArrayContiguous (P : ∀ n : ℕ, Measure (Fin n → X)) (μ : ℕ → Measure X) : Prop :=
  ∀ w : ∀ n : ℕ, Test (Fin n → X),
    Tendsto (fun n => ∫ x, w n x ∂law n (μ n)) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x, w n x ∂P n) atTop (𝓝 0)

theorem array_of_dual {T : ℝ} {τ : ℕ → ℝ} (uτ : ∀ n, τ n ∈ Icc 0 T)
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {V : ℝ → X × X → ℝ} {u : ℝ → X → ℝ}
    {P : ∀ n : ℕ, Measure (Fin n → X)} {B : ℝ → ℝ}
    (hb : IntegrableOn B (Ioo 0 T))
    (hc : ∀ᵐ t, t ∈ Ioo 0 T → Control (μ t) (V t) (u t) (B t))
    (hd : ∀ n (w : Test (Fin n → X)), ∃ E, DualTrace (τ n) μ V u (P n) w E) :
    ArrayContiguous P (fun n => μ (τ n)) := by
  intro w hw
  choose E h using fun n => hd n (w n)
  let H := fun n t => E n (min t (τ n))
  have l (n : ℕ) {t : ℝ} (ht : t < τ n) : H n =ᶠ[𝓝 t] E n := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact congrArg (E n) (min_eq_left (le_of_lt hs))
  have r (n : ℕ) {t : ℝ} (ht : τ n < t) : H n =ᶠ[𝓝 t] fun _ => E n (τ n) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact congrArg (E n) (min_eq_right (le_of_lt hs))
  have pos (n t) (ht : t ∈ Icc 0 T) : 0 ≤ H n t :=
    (h n).pos _ ⟨le_min ht.1 (uτ n).1,min_le_right _ _⟩
  have q : Backward 0 T B H := by
    refine ⟨(uτ 0).1.trans (uτ 0).2,hb,?_,pos,?_,?_,?_⟩
    · exact fun n => (h n).cont.comp (f := fun t => min t (τ n))
        (continuous_id.min continuous_const).continuousOn
        (fun _ ht => ⟨le_min ht.1 (uτ n).1,min_le_right _ _⟩)
    · refine fun n => ⟨τ n,fun t ht e => ?_⟩
      rcases e.lt_or_gt with p|p
      · exact (l n p).differentiableAt_iff.mpr ((h n).diff _ ⟨ht.1,p⟩)
      exact (r n p).differentiableAt_iff.mpr (differentiableAt_const _)
    · intro n
      filter_upwards [hc,(h n).dual,Backward.ae_ne (τ n)] with t ht hy ne ti
      rcases ne.lt_or_gt with p|p
      · rw [(l n p).deriv_eq]
        exact hy ⟨ti.1,p⟩ (fun _ => 64 * B t) continuous_const (ht ti).crude
      rw [(r n p).deriv_eq,deriv_const,abs_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans (ht ti).one_le)
    filter_upwards [hc,ae_all_iff.mpr (fun n => (h n).dual),
      ae_all_iff.mpr (fun n => Backward.ae_ne (τ n))] with t ht hy ne ti
    let R := Control.remainder (μ t) (V t) (u t)
    refine ⟨R,(ht ti).remainder_lim,?_⟩
    intro n p hp
    rcases (ne n).lt_or_gt with z|z
    · rw [(l n z).deriv_eq,(l n z).eq_of_nhds]
      exact hy n ⟨ti.1,z⟩
        (fun e => 16 * p * (B t * (e + (1/4:ℝ)^p) + R n))
        (by fun_prop) (fun y => (ht ti).test_le y hp)
    rw [(r n z).deriv_eq,deriv_const,abs_zero]
    have a := pos n _ (Ioo_subset_Icc_self ti)
    have b := zero_le_one.trans (ht ti).one_le
    have g : 0 ≤ R n := add_nonneg (mul_nonneg (by norm_num) (Centered.ghostError_nonneg _ _ _))
      (integral_nonneg fun _ => abs_nonneg _)
    positivity
  have v := q.propagate (hw.congr (fun n => by
    unfold H; rw [min_eq_right (uτ n).2,(h n).terminal]))
  exact v.congr fun n => by unfold H; rw [min_eq_left (uτ n).1,(h n).initial]

end KacLandau
end
