import KacLandau.AppendixNextFlow

/-! # Removal of the regularization on each collision-free patch -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

variable {M γ T : ℝ} {u : ℝ → Config n → ℝ}
  {W : Label n → Config n → ℝ}

theorem integrated_flux (h : Flow γ M T u) (a : Patch l χ w)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioc 0 t, ∫ x, flux l m χ w (u s) x) ≤
      t * (4*M^2 * ∫ x, price l χ w x) + ∫ s in Ioc 0 t, excess l m M χ w (u s) := by
  have r : Ioc 0 t ⊆ Icc 0 T := fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have o := flux_time l m h a c.continuous k
  have v : ContinuousOn (fun s => excess l m M χ w (u s)) (Icc 0 T) :=
    continuousOn_const.sup (o.sub continuousOn_const)
  have i := (o.integrableOn_Icc (μ := volume)).mono_set r
  have j := (v.integrableOn_Icc (μ := volume)).mono_set r
  let D := 4*M^2 * ∫ x, price l χ w x
  have y : IntegrableOn (fun _ => D) (Ioc 0 t) := integrable_const _
  refine (integral_mono i (y.add j) (fun s => ?_)).trans_eq ?_
  · dsimp only [Pi.add_apply,excess,D]
    linarith [le_max_right (0:ℝ) ((∫ x, flux l m χ w (u s) x) - D)]
  rw [integral_add' y j,setIntegral_const,Real.volume_real_Ioc_of_le ht.1,sub_zero,smul_eq_mul]

theorem square_int (i : Integrable f) (b : ∀ᵐ x, |f x| ≤ M) :
    Integrable (fun x => f x ^ 2) := by
  simp only [sq]
  exact i.mul_bdd i.1 (b.mono fun _ hx => by rwa [norm_eq_abs])

theorem square_limit (i : Integrable f) (b : ∀ᵐ x, |f x| ≤ M)
    (c : Continuous χ) (k : HasCompactSupport χ) (v : ∀ x, |χ x| ≤ 1) :
    Tendsto (fun m => ∫ x, Squared m χ f x) atTop (𝓝 (∫ x, χ x ^ 2 * f x ^ 2)) := by
  have y := (strong i).mul_const (2*M)
  rw [zero_mul] at y
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) y
  rw [Real.dist_eq,← integral_sub (squared_int j c k i)
    (moll_mul_int (w := fun x => χ x ^ 2) (square_int i b) (c.pow 2) (sq_compact k)),lOne,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((squared_int j c k i).sub (moll_mul_int (w := fun x => χ x ^ 2) (square_int i b) (c.pow 2) (sq_compact k))).abs
    (((int j i).sub i).abs.mul_const _) ?_)
  filter_upwards [b] with x hx
  dsimp only [Squared,Pi.sub_apply]
  rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_pow]
  have z := (abs_add_le _ _).trans (add_le_add (moll_bound j i b x) hx)
  refine (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (abs_nonneg _) (v x))).trans ?_
  rw [mul_comm |mollify j f x - f x|,two_mul]
  exact mul_le_mul_of_nonneg_right z (abs_nonneg _)

theorem local_energy (h : Flow γ M T u) (a : ∀ l, Patch l χ (W l))
    (g : ∀ᶠ m in atTop, Good γ χ W m) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ)
    (v : ∀ x, |χ x| ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, χ x ^ 2 * u t x ^ 2) ≤ t * (4*M^2 * ∑ l, ∫ x, price l χ (W l) x) := by
  have r := tendsto_finsetSum Finset.univ (fun l _ => error_time l h (a l) c k ht)
  rw [Finset.sum_const_zero] at r
  have e := r.const_add (t * (4*M^2 * ∑ l, ∫ x, price l χ (W l) x))
  rw [add_zero] at e
  refine le_of_tendsto_of_tendsto (square_limit (h.int t) (h.cap t ht) c.continuous k v) e ?_
  filter_upwards [g] with j hj
  rw [balance j h a hj c.continuous k ht,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => integrated_flux l j h (a l) c k ht

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
