import KacLandau.PrintedEvolution
import KacLandau.PrintedJumpCosts

/-! # A finite scaled observation interval for the printed approximation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard

variable {M b C D c T : ℝ} {κ : ℝ → ℝ} {G : ℝ → Config 2 → ℝ}

namespace Evolution

variable (e : Evolution b T G) (m : ∀ t ∈ Icc 0 T, ∀ x, G t x ≤ M)

include e m in
theorem inside_change (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (z : Budget M D (inside κ)) (p : 0 < b) (q : b^2 ≤ 1/8)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(∫ x, G t x * inside κ (b^2) x) - ∫ x, G 0 x * inside κ (b^2) x| ≤
      b^8 * D * T := by
  have y : ContDiff ℝ 2 (inside κ (b^2)) :=
    (quad_smooth d (inner_smooth _)).of_le (by norm_cast)
  rw [(e.eqn _ y (quad_compact k _)).2 t ht,add_sub_cancel_left,← Real.norm_eq_abs]
  have l := pow_pos p 2
  have dn : 0 ≤ D := (abs_nonneg _).trans
    (z _ ⟨l,q⟩ _ (fun x => ⟨e.nn t ht x,m t ht x⟩)).1
  refine (norm_setIntegral_le_of_norm_le_const (C := b^8 * D) measure_Ioc_lt_top
    (fun r hr => ?_)).trans ?_
  · have hr' : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans ht.2⟩
    simp only [op_inside d,mul_left_comm (G r _) ((b^6)^2),integral_const_mul,
      Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos (pow_pos p 6) 2)]
    refine (mul_le_mul_of_nonneg_left
      (z _ ⟨l,q⟩ _ (fun x => ⟨e.nn r hr' x,m r hr' x⟩)).2 (sq_nonneg _)).trans_eq ?_
    field_simp
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

include e m in
theorem outer_small (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (z : Budget M D (outerPrimitive κ)) (p : 0 < b) (q : b^2 ≤ 1/8)
    (t : 0 < T) (l : 2*D < T*(b*c/8)) :
    ∃ r ∈ Ioc 0 T, b * (∫ x, G r x * outside κ (b^2) x) < b*c/8+b^8*D := by
  let ψ := outerPrimitive κ (b^2)
  have y : ContDiff ℝ 2 ψ := (outerPrimitive_smooth d _).of_le (by norm_cast)
  have w : HasCompactSupport ψ := quad_compact k _
  obtain ⟨i,eq⟩ := e.eqn ψ y w
  have a (r) (hr : r ∈ Icc 0 T) :=
    z (b^2) ⟨pow_pos p 2,q⟩ (G r) (fun x => ⟨e.nn r hr x,m r hr x⟩)
  have u : ∃ r ∈ Ioc 0 T, (∫ x, G r x * op b ψ x) < b*c/8 := by
    by_contra! h
    have v := setIntegral_ge_of_const_le (μ := volume) (c := b*c/8) measurableSet_Ioc
      measure_Ioc_lt_top.ne h (i.mono_set Ioc_subset_Icc_self)
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left t.le,smul_eq_mul] at v
    unfold ψ at v
    have q' := eq T ⟨t.le,le_rfl⟩
    unfold ψ at q'
    linarith only [v,l,q',(abs_le.mp (a 0 ⟨le_rfl,t.le⟩).1).1,
      (abs_le.mp (a T ⟨t.le,le_rfl⟩).1).2]
  obtain ⟨r,hr,v⟩ := u
  have c₁ := e.cont r (Ioc_subset_Icc_self hr)
  have i₁ : Integrable (fun x => G r x * outside κ (b^2) x) :=
    (c₁.mul (quad_smooth d (outer_smooth _)).continuous).integrable_of_hasCompactSupport
      (quad_compact k _).mul_left
  have i₂ : Integrable (fun x => G r x * laplacian ψ x) :=
    (c₁.mul (laplacian_cont y)).integrable_of_hasCompactSupport (laplacian_compact w).mul_left
  have rel (x) : G r x * op b ψ x = b * (G r x * outside κ (b^2) x) +
      (b^6)^2 * (G r x * laplacian ψ x) := by
    rw [show op b ψ x = _ from op_outerPrimitive d p q x]
    unfold ψ
    ring
  simp only [rel,integral_add (i₁.const_mul b) (i₂.const_mul _),integral_const_mul] at v
  have heat : (b^6)^2 * |∫ x, G r x * laplacian ψ x| ≤ b^8*D := by
    refine (mul_le_mul_of_nonneg_left (a r (Ioc_subset_Icc_self hr)).2 (sq_nonneg _)).trans_eq ?_
    field_simp
  refine ⟨r,hr,?_⟩
  rw [← abs_of_nonneg (sq_nonneg (b^6)),← abs_mul] at heat
  linarith only [v,(abs_le.mp heat).1]

end Evolution

theorem separate_ramps (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    (p : 0 < M) (q : 0 < c) :
    ∃ C > 0, ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ G, Evolution b (C/b) G →
      (∀ t ∈ Icc 0 (C/b), ∀ x, G t x ≤ M) →
      c ≤ (∫ x, G 0 x * inside κ (b^2) x) →
      ∃ t ∈ Ioc 0 (C/b), c/2 ≤
        (∫ x, G t x * inside κ (b^2) x) - ∫ x, G t x * outside κ (b^2) x := by
  obtain ⟨A,_,a⟩ := inside_budget p d k
  obtain ⟨D,y,u⟩ := outer_budget p d k
  let C := 8*(2*D+1)/c
  have l : 0 < C := by unfold C; positivity
  have g (z : ℝ) : ∀ᶠ b in 𝓝[>] (0:ℝ), b^7 * z < c/8 :=
    (show Continuous (fun b : ℝ => b^7*z) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simp; positivity))
  have r : ∀ᶠ b in 𝓝[>] (0:ℝ), b^2 < 1/8 :=
    (show Continuous (fun b : ℝ => b^2) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num))
  refine ⟨C,l,?_⟩
  filter_upwards [self_mem_nhdsWithin,r,g D,g (A*C)] with b (z : 0 < b) h h₁ h₂
  intro G e m i
  have t : 2*D < C/b * (b*c/8) := by
    rw [show C/b * (b*c/8) = 2*D+1 by unfold C; field_simp]
    linarith
  obtain ⟨s,hs,o⟩ := e.outer_small m d k u z h.le (div_pos l z) t
  have w := (abs_le.mp (e.inside_change m d k a z h.le (Ioc_subset_Icc_self hs))).1
  rw [show b^8 * A * (C/b) = b^7 * (A*C) by field_simp] at w
  have t₁ : (∫ x, G s x * outside κ (b^2) x) < c/4 := by
    apply lt_of_mul_lt_mul_left _ z.le
    linarith only [o,mul_lt_mul_of_pos_left h₁ z]
  exact ⟨s,hs,by linarith only [q,i,h₂,w,t₁]⟩

end KacLandau.Appendix.Printed
end
