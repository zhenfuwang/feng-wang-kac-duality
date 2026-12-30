import KacLandau.AppendixNextKernelTest

/-! # The local energy estimate on the complement of the collision set -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


variable {M : ℝ}

structure Patch (l : Label n) (χ w : Config n → ℝ) : Prop where
  diff : ContDiff ℝ 1 w
  compact : HasCompactSupport w
  inv : ∀ s x, w (hit l s x) = w x
  nn : ∀ x, 0 ≤ w x
  lower : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ tsupport χ, b ≤ w x

theorem scalar {W b q r d : ℝ} (u : 0 < b) (h : b ≤ W) :
    -(2*q+4*d)*(W*q+r) ≤ 4*W*d^2 + 2/b*r^2 := by
  have p := u.trans_le h
  apply le_trans (b := 4*W*d^2 + 2/W*r^2)
  · field_simp
    nlinarith [sq_nonneg (W*q+W*d+r/2),sq_nonneg (W*d+r/2),sq_nonneg (r:ℝ)]
  gcongr

def heat (l : Label n) (m : ℕ) (w f : Config n → ℝ) :=
  curvature l (mollify m (fun y => w y * f y))

def flux (l : Label n) (m : ℕ) (χ w f : Config n → ℝ) (x : Config n) :=
  2 * χ x ^ 2 * mollify m f x * heat l m w f x

def price (l : Label n) (χ w : Config n → ℝ) (x : Config n) :=
  w x * tangent l χ x ^ 2

theorem sq_compact (t : HasCompactSupport χ) : HasCompactSupport (fun x => χ x ^ 2) :=
  HasCompactSupport.intro t.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

theorem price_int (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ) (d : Continuous w) :
    Integrable (price l χ w) := by
  refine (d.mul ((tangent_cont l c).pow 2)).integrable_of_hasCompactSupport ?_
  exact (sq_compact (tangent_compact l t)).mul_left

theorem heat_cont (d : Continuous w) (k : HasCompactSupport w) (i : Integrable f) :
    Continuous (heat l m w f) :=
  curvature_cont _ _ (moll_diff m (moll_mul_int i d k))

theorem flux_int (c : Continuous χ) (t : HasCompactSupport χ) (d : Continuous w)
    (k : HasCompactSupport w) (i : Integrable f) : Integrable (flux l m χ w f) := by
  refine (((continuous_const.mul (c.pow 2)).mul (smooth m i).continuous).mul
    (heat_cont l m d k i)).integrable_of_hasCompactSupport ?_
  exact (sq_compact t).mul_left.mul_right.mul_right


def probe (m : ℕ) (χ f : Config n → ℝ) (x : Config n) :=
  2 * χ x ^ 2 * mollify m f x

theorem probe_diff (c : ContDiff ℝ 1 χ) (i : Integrable f) :
    ContDiff ℝ 1 (probe m χ f) :=
  (contDiff_const.mul (c.pow 2)).mul (smooth m i)

theorem probe_compact (f : Config n → ℝ) (t : HasCompactSupport χ) :
    HasCompactSupport (probe m χ f) :=
  (sq_compact t).mul_left.mul_right

theorem probe_X (c : ContDiff ℝ 1 χ) (i : Integrable f) (x : Config n) :
    tangent l (probe m χ f) x =
      (2*(χ x * tangent l (mollify m f) x) + 4*(mollify m f x * tangent l χ x)) * χ x := by
  have a := (c.differentiable one_ne_zero x).hasFDerivAt
  have b := ((smooth m i).differentiable one_ne_zero x).hasFDerivAt
  have z : probe m χ f = fun y => (2:ℝ) • (χ y * χ y * mollify m f y) := by
    ext; simp only [probe,smul_eq_mul]; ring
  rw [z,tangent]
  erw [(((a.mul a).mul b).const_smul (2:ℝ)).fderiv]
  simp only [tangent,Pi.mul_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem flux_ibp (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (d : Continuous w) (k : HasCompactSupport w) (i : Integrable f) :
    (∫ x, flux l m χ w f x) = ∫ x, -tangent l (probe m χ f) x *
      tangent l (mollify m (fun y => w y * f y)) x := by
  have v := moll_diff m (moll_mul_int i d k)
  have z := weak_of_smooth l (tangent_diff l v)
    _ (probe_diff m c i) (probe_compact m f t)
  simp only [twice_tangent l v] at z
  rw [← integral_neg] at z
  simpa only [flux,probe,heat,neg_mul,mul_comm] using z


theorem flux_le (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (h : Patch l χ w) (p : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m {f : Config n → ℝ}, Integrable f → (∀ᵐ x, |f x| ≤ M) →
      (∫ x, flux l m χ w f x) ≤
        4*M^2 * (∫ x, price l χ w x) + C * lOne (err l m χ w f) := by
  obtain ⟨b,u,e⟩ := h.lower
  obtain ⟨A,a,z⟩ := cost l h.diff h.compact c.continuous t
  refine ⟨2/b*(A*M),by positivity,fun m f i r => ?_⟩
  have v := moll_diff m (moll_mul_int i h.diff.continuous h.compact)
  have j : Integrable (fun x => -tangent l (probe m χ f) x *
      tangent l (mollify m (fun y => w y * f y)) x) :=
    ((tangent_cont l (probe_diff m c i)).neg.mul
      (tangent_cont l (v.of_le (by decide)))).integrable_of_hasCompactSupport
        (tangent_compact l (probe_compact m f t)).neg.mul_right
  rw [flux_ibp l m c t h.diff.continuous h.compact i,lOne,← integral_const_mul,
    ← integral_const_mul,← integral_add ((price_int l c t h.diff.continuous).const_mul _)
      ((err_int l m i h.diff.continuous h.compact c.continuous t).abs.const_mul _)]
  apply integral_mono j (((price_int l c t h.diff.continuous).const_mul _).add
      ((err_int l m i h.diff.continuous h.compact c.continuous t).abs.const_mul _))
  intro x
  dsimp only [Pi.add_apply,price]
  rw [probe_X l m c i]
  by_cases g : x ∈ tsupport χ
  · let q := χ x * tangent l (mollify m f) x
    let d := mollify m f x * tangent l χ x
    have y := scalar (q := q) (r := err l m χ w f x) (d := d) u (e x g)
    have eq : w x * q + err l m χ w f x =
        χ x * tangent l (mollify m (fun y => w y * f y)) x := by
      unfold q err remainder
      ring
    rw [eq,← mul_assoc,neg_mul] at y
    refine y.trans (add_le_add ?_ ?_)
    · have s : mollify m f x ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (moll_bound m i r x) 2
      unfold d
      rw [mul_pow]
      calc
        _ ≤ 4 * w x * (M ^ 2 * tangent l χ x ^ 2) := by
          have := h.nn x
          gcongr
        _ = _ := by ring
    rw [mul_assoc (2/b) (A*M),← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((z m i).2 M r x) (abs_nonneg _)) (by positivity)
  simp only [err,tangent_zero l g,image_eq_zero_of_notMem_tsupport g,zero_mul,mul_zero,
    abs_zero,zero_pow (by decide : 2 ≠ 0),neg_zero,add_zero,le_refl]

def excess (l : Label n) (m : ℕ) (M : ℝ) (χ w f : Config n → ℝ) :=
  max 0 ((∫ x, flux l m χ w f x) - 4*M^2 * ∫ x, price l χ w x)

theorem excess_lim (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ) (h : Patch l χ w)
    (p : 0 < M) (i : Integrable f) (r : ∀ᵐ x, |f x| ≤ M) :
    Tendsto (fun m => excess l m M χ w f) atTop (𝓝 0) := by
  obtain ⟨C,q,v⟩ := flux_le l c t h p
  have y := (commutator l h.diff h.compact h.inv c.continuous t i).const_mul C
  rw [mul_zero] at y
  exact squeeze_zero (fun _ => le_max_left _ _) (fun m =>
    max_le (mul_nonneg q (lOne_nn _)) (by linarith [v m i r])) y

theorem excess_bdd (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ) (h : Patch l χ w)
    (p : 0 < M) : ∃ B : ℝ, ∀ m {f : Config n → ℝ}, Integrable f →
    (∀ᵐ x, |f x| ≤ M) → lOne f ≤ 2 → ‖excess l m M χ w f‖ ≤ B := by
  obtain ⟨C,q,v⟩ := flux_le l c t h p
  obtain ⟨D,a,z⟩ := cost l h.diff h.compact c.continuous t
  refine ⟨C*(D*2),fun m f i r j => ?_⟩
  rw [excess,Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ((show _ ≤ C*lOne (err l m χ w f) by
    linarith [v m i r]).trans ?_)
  exact mul_le_mul_of_nonneg_left ((z m i).1.trans (mul_le_mul_of_nonneg_left j a.le)) q

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
