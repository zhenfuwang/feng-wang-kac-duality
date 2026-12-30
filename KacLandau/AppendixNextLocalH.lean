import KacLandau.AppendixNextForce

/-! # Entropy production on a fixed patch -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

open Barrier.Entropy
variable {M γ T δ a : ℝ} {u : ℝ → Config n → ℝ} {W : Label n → Config n → ℝ}
variable {k : ℕ}

variable {C K s : ℝ} {U : ℝ → Config n → ℝ}


theorem H_true (h : Positive γ M T u) (c : Continuous χ) (t : HasCompactSupport χ)
    (hs : s ∈ Icc 0 T) {L : ℝ} (p : 0 ≤ δ) (q : δ ≤ L) :
    Integrable (H χ (add δ (u s))) := by
  obtain ⟨A,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M+L)).bddAbove_image
    Real.continuous_mul_log.norm.continuousOn
  refine (((c.pow 2).integrable_of_hasCompactSupport (sq_compact t)).mul_const A).mono'
    ((c.pow 2).aestronglyMeasurable.mul (Real.continuous_mul_log.comp_aestronglyMeasurable
      ((h.int s).1.add aestronglyMeasurable_const))) ?_
  filter_upwards [h.cap s hs] with x hx
  rw [H,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b (mem_image_of_mem _ (show add δ (u s) x ∈ Icc 0 (M+L)
    from ⟨add_nonneg (h.posVal s x) p,add_le_add ((le_abs_self _).trans hx) q⟩))) (sq_nonneg _)

theorem H_lim (h : Positive γ M T u) (v : Constants M δ a C K) (c : Continuous χ)
    (t : HasCompactSupport χ) (e : ∀ x, |χ x| ≤ 1) (hs : s ∈ Icc 0 T) :
    Tendsto (fun j => ∫ x, H χ (reg j δ (u s)) x) atTop
      (𝓝 (∫ x, H χ (add δ (u s)) x)) := by
  have z := (strong (h.int s)).const_mul K
  rw [mul_zero] at z
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) z
  have y := H_true h c t hs v.d.le le_rfl
  have r := H_int c t (reg_diff j δ (h.int s)).continuous
  rw [Real.dist_eq,← integral_sub r y,lOne,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (r.sub y).abs
    (((int j (h.int s)).sub (h.int s)).abs.const_mul K) ?_)
  filter_upwards [h.cap s hs] with x hx
  have l : add δ (u s) x ∈ Icc δ (M+δ) :=
    ⟨le_add_of_nonneg_left (h.posVal s x),add_le_add_left ((le_abs_self _).trans hx) _⟩
  have g (y : ℝ) (hy : y ∈ Icc δ (M+δ)) : HasDerivAt (fun y => y*log y) (D y) y := by
    simpa only [D,mul_one] using entropy_deriv (hasDerivAt_id' y) (v.d.trans_le hy.1)
  have a' := (convex_Icc (𝕜 := ℝ) δ (M+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (g y hy).hasDerivWithinAt)
    (fun y hy => by rw [norm_eq_abs]; exact (v.bounds y hy).2.2) l
    (reg_range j δ (h.int s) (h.posVal s) (h.cap s hs) x)
  dsimp only [H,Pi.sub_apply]
  rw [← mul_sub,abs_mul,abs_pow]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (e x))).trans ?_
  simpa only [reg,add,norm_eq_abs,add_sub_add_right_eq_sub] using a'

theorem boundH (h : Positive γ M T u) (v : Constants M δ a C K)
    (b : ∀ j, Patch j χ (W j)) (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (g : Good γ χ W m) (q : Step γ k U) (hs : s ∈ Icc 0 T) :
    ((∫ x, H χ (reg m δ (u s)) x) - ∫ x, H χ (reg m δ (u 0)) x) +
      a * (∫ y in Ioc 0 s, force χ (add δ (u y)) (U y)) ≤
    (∫ y in Ioc 0 s, delta m a δ C χ W u U y) + s*(C * ∑ j, ∫ x, price j χ (W j) x) := by
  have sub : Ioc 0 s ⊆ Icc 0 T := fun _ hy => ⟨hy.1.le,hy.2.trans hs.2⟩
  have i (j) := ((fluxH_time j m h v (b j) c t).integrableOn_Icc (μ := volume)).mono_set sub
  have j := (force_time h c.continuous t q δ).mono_set sub
  have y := delta_int m h v b c t q hs
  let R := C * ∑ j, ∫ x, price j χ (W j) x
  have d : IntegrableOn (fun _ => R) (Ioc 0 s) := integrable_const _
  rw [balanceH m h v b g c t hs,← integral_finsetSum _ (fun l _ => i l),← integral_const_mul,
    ← integral_add (integrable_finsetSum _ (fun l _ => i l)) (j.const_mul a)]
  refine (integral_mono ((integrable_finsetSum _ (fun l _ => i l)).add (j.const_mul a))
    (y.add d) (fun x => ?_)).trans_eq ?_
  · exact sub_le_iff_le_add.mp (le_max_right _ _)
  rw [integral_add' y d,setIntegral_const,Real.volume_real_Ioc_of_le hs.1,sub_zero,smul_eq_mul]

theorem localH (h : Positive γ M T u) (v : Constants M δ a C K)
    (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ) (e : ∀ x, |χ x| ≤ 1)
    (z : Away χ) (q : Step γ k U) (hs : s ∈ Icc 0 T) :
    ((∫ x, H χ (add δ (u s)) x) - ∫ x, H χ (add δ (u 0)) x) +
      a * (∫ y in Ioc 0 s, force χ (add δ (u y)) (U y)) ≤
    s*(C * ∑ j, ∫ x, price j χ (rate γ j) x) := by
  obtain ⟨W,b,g,r⟩ := build_full γ t z
  have a' (j x) : price j χ (rate γ j) x = price j χ (W j) x := by
    by_cases hx : x ∈ tsupport χ
    · rw [price,price,r x hx]
    simp [price,tangent_zero _ hx]
  simp only [a']
  have u' := (delta_limit h v b c t e r q hs).add_const (s*(C * ∑ j, ∫ x, price j χ (W j) x))
  rw [zero_add] at u'
  refine le_of_tendsto_of_tendsto (((H_lim h v c.continuous t e hs).sub
    (H_lim h v c.continuous t e ⟨le_rfl,hs.1.trans hs.2⟩)).add_const _) u' ?_
  exact g.mono fun m gm => boundH m h v b c t gm q hs

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
