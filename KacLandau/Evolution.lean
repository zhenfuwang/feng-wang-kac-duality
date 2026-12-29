import KacLandau.Scheme
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Continuous-time evolution obtained from a positive scheme -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau.Scheme

variable {X : Type*} [MeasureSpace X] (S : Scheme X) {f a d : X → ℝ}

theorem limit (hf : Integrable f) (w : Test X) (t : ℝ) :
    Tendsto (fun m => pair f (S.atTime m t w)) subnet (𝓝 (S.value f w t)) :=
  bounded_subnet (fun _ => pair_le hf _)

theorem zero (hf : Integrable f) (w : Test X) : S.value f w 0 = pair f w := by
  have h := S.limit hf w 0
  simp only [atTime,Grid.count_zero,atStep,Function.iterate_zero_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem positive (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (w : Test X) (t : ℝ) :
    0 ≤ S.value f w t :=
  ge_of_tendsto' (S.limit hf w t) fun m =>
    integral_nonneg fun x => mul_nonneg (hn x) ((S.atTime m t w).nonneg x)

theorem sub (hf : Integrable f) (ha : Integrable a) (w : Test X) (t : ℝ) :
    S.value (f-a) w t = S.value f w t - S.value a w t := by
  apply tendsto_nhds_unique (S.limit (hf.sub ha) w t)
  exact ((S.limit hf w t).sub (S.limit ha w t)).congr fun m => (pair_sub hf ha _).symm

theorem smul (hf : Integrable f) (c : ℝ) (w : Test X) (t : ℝ) :
    S.value (c • f) w t = c * S.value f w t := by
  apply tendsto_nhds_unique (S.limit (hf.smul c) w t)
  exact ((S.limit hf w t).const_mul c).congr fun m => (pair_mul c f _).symm

theorem diff (hf : Integrable f) (ha : Integrable a) (w : Test X) (t : ℝ) :
    |S.value f w t - S.value a w t| ≤ lOne (f-a) :=
  le_of_tendsto' ((S.limit hf w t).sub (S.limit ha w t)).abs fun _ => pair_diff hf ha _

variable {S}

theorem Dense.cont (h : S.Dense) (hf : Integrable f) (w : Test X) :
    ContinuousOn (S.value f w) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,hc⟩ := h.modulus hf (half_pos he)
  have l : Tendsto (fun s => ε / 2 + C * |s - t|) (𝓝[Ici 0] t) (𝓝 (ε / 2)) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ici (0:ℝ)) (a := t))).sub_const
      t).abs.const_mul C |>.const_add (ε / 2)
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (half_lt_self he))] with s hs b
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ b
  exact le_of_tendsto_of_tendsto ((S.limit hf w s).sub (S.limit hf w t)).abs
    ((((S.time_lim hs).sub (S.time_lim ht)).abs.const_mul C).const_add (ε/2))
    ((hc.filter_mono subnet_le).mono fun m hm => hm w _ _)

theorem Dense.taylor (h : S.Dense) (v : S.Valid f d) (w : Test X) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      |S.value f w s - S.value f w t - (s-t) * S.value d w t| ≤
        |s-t| * (2 * ε + C * |s-t|) := by
  obtain ⟨C,b,c⟩ := h.modulus v.int' he
  refine ⟨C,b,fun s t hs ht => ?_⟩
  have l := (S.time_lim hs).sub (S.time_lim ht)
  refine le_of_tendsto_of_tendsto (((S.limit v.int w s).sub (S.limit v.int w t)).sub
    (l.mul (S.limit v.int' w t))).abs
    (l.abs.mul ((l.abs.const_mul C).const_add (2*ε))) ?_
  filter_upwards [c.filter_mono subnet_le,(v.jump he).filter_mono subnet_le] with m cm jm
  exact S.toGrid.linearize m (F := fun i => pair f (S.atStep m i w))
    (G := fun i => pair d (S.atStep m i w)) b (jm w) (cm w) _ _

theorem Dense.deriv (h : S.Dense) (v : S.Valid f d) (w : Test X) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (S.value f w) (S.value d w t) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,hc⟩ := h.taylor v w (show 0 < ε/4 by positivity)
  have l : Tendsto (fun s => C * |s-t|) (𝓝[≠] t) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 t)).sub_const t).abs.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := {t}ᶜ))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),
    l.eventually (gt_mem_nhds (half_pos he))] with s hs a b
  have p := abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hs))
  rw [Real.dist_eq,slope_def_field,div_sub' (sub_ne_zero.mpr (show s ≠ t from hs)),abs_div]
  refine (div_lt_iff₀ p).mpr ?_
  refine (hc s t (le_of_lt a) ht.le).trans_lt ?_
  rw [mul_comm ε]
  exact mul_lt_mul_of_pos_left (by linarith) p

end KacLandau.Scheme
end
