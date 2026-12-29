import KacLandau.EntropyRootCommute
import KacLandau.EntropyRootEnvelope

/-!
# Square-root chain rule for weak derivatives along the angular fields

The first limit uses a fixed positive offset in the square root. The
second limit removes this offset and uses that the proposed derivative
vanishes on the vacuum set. Both limits are local in the test function.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {f q r φ : Config n → ℝ} {l : Label n} {δ : ℝ}

theorem smooth_chain (l : Label n) (d : ContDiff ℝ 1 f) (a : ∀ x, 0 ≤ f x) (p : 0 < δ) :
    WeakAngular l (fun x => √(f x + δ)) (fun x => tangent l f x / (2*√(f x+δ))) := by
  have b (x) : 0 < f x + δ := add_pos_of_nonneg_of_pos (a x) p
  have c : ContDiff ℝ 1 (fun x => √(f x + δ)) :=
    (d.add contDiff_const).sqrt (fun x => (b x).ne')
  have e (x) : tangent l (fun y => √(f y + δ)) x = tangent l f x / (2*√(f x+δ)) := by
    have h := (d.differentiable one_ne_zero x).hasFDerivAt
    simp only [tangent,((h.add_const δ).sqrt (b x).ne').fderiv,_root_.smul_apply,smul_eq_mul]
    ring
  intro u t k
  have h := angular_ibp l (continuous_const (y := (1:ℝ))) (fun _ _ => rfl) t k c
  simp only [one_mul,e] at h
  have j := congrArg Neg.neg h
  simp only [neg_neg] at j
  simpa only [mul_comm] using j.symm

theorem left_bound (d : Continuous φ) (k : HasCompactSupport φ)
    {D : Config n → ℝ} (i : Integrable D) (B : ℝ) :
    Integrable (fun x => (D x + B + 1) * |φ x|) := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuous d
  simp_rw [add_mul]
  have j := (d.integrable_of_hasCompactSupport k (μ := volume)).abs
  have a := i.mul_bdd d.abs.aestronglyMeasurable (ae_of_all _ fun x =>
    show ‖|φ x|‖ ≤ C by simpa using h x)
  exact (a.add (j.const_mul _)).add (j.const_mul _)

theorem left_ineq {a b D B z : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) (h : a ≤ D) (j : b ≤ B) :
    ‖√(a+b) * z‖ ≤ (D+B+1) * |z| := by
  rw [norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  nlinarith [sq_sqrt (add_nonneg u v),sq_nonneg (√(a+b) - 1)]

theorem offset_chain (i : Integrable f) (j : Integrable q) (w : WeakAngular l f q)
    (a : ∀ x, 0 ≤ f x) (p : 0 < δ) :
    WeakAngular l (fun x => √(f x + δ)) (fun x => q x / (2*√(f x+δ))) := by
  obtain ⟨m,D,E,b,c,h,e⟩ := common i j
  intro u d k
  have y (r) := smooth_chain l (smooth (m r) i) (nn (m r) a) p u d k
  simp only [commute l _ i w] at y
  have t := tangent_cont l d
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuous d.continuous
  refine tendsto_nhds_unique (f := fun r =>
    ∫ x, mollify (m r) q x / (2*√(mollify (m r) f x + δ)) * u x)
    (tendsto_integral_of_dominated_convergence _ (fun r => ?_)
      ((c.div_const (2*√δ)).mul_const C) (fun r => ?_) ?_) ?_
  · have z (x) := add_pos_of_nonneg_of_pos (nn (m r) a x) p
    exact (((smooth (m r) j).continuous.div
      (((smooth (m r) i).continuous.add continuous_const).sqrt.const_mul _)
      (fun x => (mul_pos zero_lt_two (sqrt_pos.mpr (z x))).ne')).mul
        d.continuous).aestronglyMeasurable
  · filter_upwards [e] with x hx
    rw [norm_mul,norm_div,norm_of_nonneg (mul_pos zero_lt_two
      (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (nn (m r) a x) p))).le]
    refine mul_le_mul (div_le_div₀ ((abs_nonneg _).trans (hx.1 r)) (hx.1 r)
      (mul_pos zero_lt_two (sqrt_pos.mpr p)) ?_) (hC x) (norm_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_left (nn (m r) a x)))
        zero_le_two
    exact div_nonneg ((abs_nonneg _).trans (hx.1 r)) (by positivity)
  · filter_upwards [h,e] with x hx ex
    exact (ex.2.div (((hx.2.add_const δ).sqrt).const_mul 2)
      (mul_pos zero_lt_two (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (a x) p))).ne').mul_const _
  simp_rw [y]
  refine Tendsto.neg (tendsto_integral_of_dominated_convergence _
    (fun r => ((((smooth (m r) i).continuous.add continuous_const).sqrt).mul
      t).aestronglyMeasurable) (left_bound t (tangent_compact l k) b δ) (fun r => ?_) ?_)
  · filter_upwards [h] with x hx
    exact left_ineq (nn (m r) a x) p.le ((le_abs_self _).trans (hx.1 r)) le_rfl
  filter_upwards [h] with x hx
  exact (hx.2.add_const δ).sqrt.mul_const _


theorem chain (i : Integrable f) (j : Integrable q) (w : WeakAngular l f q)
    (a : ∀ x, 0 ≤ f x) (b : ∀ x, q x = 2 * √(f x) * r x)
    (z : ∀ x, f x = 0 → r x = 0)
    (h : ∀ u : Config n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      Integrable (fun x => r x * u x)) : WeakAngular l (fun x => √(f x)) r := by
  intro u d k
  have y (m) := offset_chain i j w a (radius_pos m) u d k
  have t := tangent_cont l d
  have p (m x) : 0 < 2 * √(f x + radius m) := mul_pos zero_lt_two
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (a x) (radius_pos m)))
  refine tendsto_nhds_unique (f := fun m =>
    ∫ x, q x / (2*√(f x+radius m)) * u x)
    (tendsto_integral_of_dominated_convergence _ (fun m => ?_)
      (h u d k).norm (fun m => ?_) ?_) ?_
  · exact ((j.aemeasurable.div ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (i.aemeasurable.add (aemeasurable_const (b := radius m)))).const_mul 2)).mul
      d.continuous.aemeasurable).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul,norm_mul,norm_div,b,norm_mul,norm_of_nonneg (p m x).le,
      norm_of_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (p m x)).mpr ?_) (norm_nonneg _)
    rw [mul_comm ‖r x‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_add_of_nonneg_right (radius_pos m).le)) zero_le_two) (norm_nonneg _)
  · refine ae_of_all _ fun x => ?_
    rcases (a x).eq_or_lt with e|e
    · simp [b,z x e.symm]
    have p := mul_pos zero_lt_two (sqrt_pos.mpr e)
    have v := (tendsto_const_nhds (x := q x)).div
      (((radius_lim.const_add (f x)).sqrt).const_mul 2) (by simpa using p.ne')
    rw [add_zero,b,mul_div_cancel_left₀ _ p.ne'] at v
    rw [b]
    exact v.mul_const _
  simp_rw [y]
  refine Tendsto.neg (tendsto_integral_of_dominated_convergence _
    (fun m => ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (i.aemeasurable.add (aemeasurable_const (b := radius m)))).mul
        t.aemeasurable).aestronglyMeasurable) (left_bound t (tangent_compact l k) i 1) (fun m => ?_) ?_)
  · exact ae_of_all _ fun x => left_ineq (a x) (radius_pos m).le le_rfl (by unfold radius; rw [div_le_iff₀ (by positivity)]; simp)
  exact ae_of_all _ fun x => by simpa only [add_zero] using
    (radius_lim.const_add (f x)).sqrt.mul_const (tangent l u x)

end KacLandau.Barrier.Entropy.Root
end
