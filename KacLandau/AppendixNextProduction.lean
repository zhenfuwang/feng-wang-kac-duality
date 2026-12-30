import KacLandau.AppendixNextUnique
import KacLandau.EntropyRootDissipation

/-! # Local entropy production tested against an angular vector field -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

open Barrier.Entropy
variable {M γ T δ a : ℝ} {u : ℝ → Config n → ℝ} {W : Label n → Config n → ℝ}
variable {k : ℕ}

def D (v : ℝ) := 1 + log v
def E (a v : ℝ) := v * (4*a + (D v)^2 + 2*(2*a-D v)^2/(1-a))
def J (a v : ℝ) := (1+1/(2*(1-a)))/v

set_option maxHeartbeats 800000 in
theorem exact_scalar {W q r t z v : ℝ} (p : 0 < v) (w : 0 < W) (b : 0 ≤ a) (h : a < 1) :
    -(q/v+2*D v*t)*(W*q+r) + a*W*(2*z*q+4*z*t*v-z^2*v) ≤
      E a v * (W*t^2) + J a v / W * r^2 := by
  have u := sub_pos.mpr h
  have e : 0 ≤ a * W / v * (q+2*t*v-z*v)^2 +
      W*(1-a)/(2*v)*(q-2*v*(2*a-D v)*t/(1-a))^2 +
      W*(1-a)/(2*v)*(q+r/((1-a)*W))^2 +
      1/(W*v)*(W*v*D v*t+r)^2 := by positivity
  rw [← sub_nonneg]
  refine le_trans e (le_of_eq ?_)
  unfold E J
  field_simp
  ring

structure Constants (M δ a C K : ℝ) : Prop where
  d : 0 < δ
  l : 0 ≤ a
  r : a < 1
  p : 0 < K
  bounds : ∀ v ∈ Icc δ (M+δ), E a v ≤ C ∧ J a v ≤ K ∧ |D v| ≤ K

theorem constants (M : ℝ) (p : 0 < δ) (b : 0 ≤ a) (h : a < 1) :
    ∃ C K, Constants M δ a C K := by
  have d : ContinuousOn D (Icc δ (M+δ)) :=
    continuousOn_const.add (continuousOn_id.log fun x hx => (p.trans_le hx.1).ne')
  have e : ContinuousOn (E a) (Icc δ (M+δ)) :=
    continuousOn_id.mul ((continuousOn_const.add (d.pow 2)).add
      ((continuousOn_const.mul ((continuousOn_const.sub d).pow 2)).div_const _))
  have j : ContinuousOn (J a) (Icc δ (M+δ)) :=
    continuousOn_const.div continuousOn_id (fun x hx => (p.trans_le hx.1).ne')
  obtain ⟨C,c⟩ := isCompact_Icc.bddAbove_image e
  obtain ⟨A,r⟩ := isCompact_Icc.bddAbove_image j
  obtain ⟨B,s⟩ := isCompact_Icc.bddAbove_image d.abs
  exact ⟨C,max 1 (max A B),p,b,h,one_pos.trans_le (le_max_left _ _),
    fun v hv => ⟨c (mem_image_of_mem _ hv),
      le_max_of_le_right (le_max_of_le_left (r (mem_image_of_mem _ hv))),
      le_max_of_le_right (le_max_of_le_right (s (mem_image_of_mem _ hv)))⟩⟩

def probeH (χ f : Config n → ℝ) (x : Config n) := χ x ^ 2 * D (f x)

theorem probeH_diff (c : ContDiff ℝ 1 χ) (d : ContDiff ℝ 1 f) (p : ∀ x, 0 < f x) :
    ContDiff ℝ 1 (probeH χ f) :=
  (c.pow 2).mul (contDiff_const.add (d.log fun x => (p x).ne'))

theorem probeH_X (c : ContDiff ℝ 1 χ) (d : ContDiff ℝ 1 f) (p : ∀ x, 0 < f x) (x) :
    tangent l (probeH χ f) x = (χ x * tangent l f x / f x +
      2*D (f x)*tangent l χ x) * χ x := by
  have y := (c.differentiable one_ne_zero x).hasFDerivAt
  have v := (d.differentiable one_ne_zero x).hasFDerivAt
  rw [show probeH χ f = fun z => χ z * χ z * (1 + log (f z)) by
    ext; simp [probeH,D,sq],tangent]
  erw [((y.mul y).mul ((v.log (p x).ne').const_add (1:ℝ))).fderiv]
  simp only [tangent,_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply,D]
  ring

def priceH (l : Label n) (χ f w z : Config n → ℝ) (x : Config n) :=
  χ x ^ 2 * f x * potential l w z x

theorem shift_test {z : Config n → ℝ} (c : ContDiff ℝ 1 χ) (d : ContDiff ℝ 1 f)
    (e : ContDiff ℝ 1 z) (x : Config n) :
    tangent l (fun y => χ y ^ 2 * f y * z y) x =
      2*χ x*tangent l χ x*f x*z x + χ x^2*tangent l f x*z x +
      χ x^2*f x*tangent l z x := by
  have y := (c.differentiable one_ne_zero x).hasFDerivAt
  have v := (d.differentiable one_ne_zero x).hasFDerivAt
  have t := (e.differentiable one_ne_zero x).hasFDerivAt
  simp only [sq,tangent]
  erw [(((y.mul y).mul v).mul t).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring


theorem field_eq {z : Config n → ℝ} (h : Patch l χ w)
    (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ) (d : ContDiff ℝ 1 f)
    (e : ContDiff ℝ 1 z) :
    (∫ x, priceH l χ f w z x) =
      ∫ x, w x * (2*(χ x*z x)*(χ x*tangent l f x) +
        4*(χ x*z x)*tangent l χ x*f x - (χ x*z x)^2*f x) := by
  have a := ((c.pow 2).mul d).mul e
  have j := angular_integral_zero l h.diff.continuous h.inv a
    (sq_compact t).mul_right.mul_right
  have i : Integrable (priceH l χ f w z) :=
    (((c.continuous.pow 2).mul d.continuous).mul (potential_cont l h.diff.continuous e)).integrable_of_hasCompactSupport (sq_compact t).mul_right.mul_right
  have b : Integrable (fun x => w x * tangent l (fun y => χ y ^ 2 * f y * z y) x) :=
    (h.diff.continuous.mul (tangent_cont l a)).integrable_of_hasCompactSupport
      (tangent_compact l (sq_compact t).mul_right.mul_right).mul_left
  have v : (∫ x, w x * tangent l (fun y => χ y ^ 2 * f y * z y) x) = 0 := j
  conv_lhs =>
    rw [← add_zero (∫ x, priceH l χ f w z x),← mul_zero (2:ℝ),← v,← integral_const_mul,
      ← integral_add i (b.const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [shift_test l c d e,priceH,potential]
  ring

def reg (m : ℕ) (δ : ℝ) (f : Config n → ℝ) (x : Config n) := mollify m f x + δ

theorem reg_diff (δ : ℝ) (i : Integrable f) : ContDiff ℝ 1 (reg m δ f) :=
  (smooth m i).add contDiff_const

theorem reg_X (δ : ℝ) (i : Integrable f) (x) :
    tangent l (reg m δ f) x = tangent l (mollify m f) x :=
  by rw [tangent,tangent]; erw [(((smooth m i).differentiable one_ne_zero x).hasFDerivAt.add_const δ).fderiv]

theorem reg_range (δ : ℝ) (i : Integrable f) (p : ∀ x, 0 ≤ f x) (b : ∀ᵐ x, |f x| ≤ M)
    (x : Config n) : reg m δ f x ∈ Icc δ (M+δ) :=
  ⟨le_add_of_nonneg_left (Root.nn m p _),add_le_add_left
    ((le_abs_self _).trans (moll_bound m i b _)) _⟩

variable {C K : ℝ}

set_option maxHeartbeats 700000 in
theorem entropy_flux (h : Patch l χ w) (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (v : Constants M δ a C K) (pm : 0 < M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m {f z : Config n → ℝ}, Integrable f → (∀ x, 0 ≤ f x) →
      (∀ᵐ x, |f x| ≤ M) → ContDiff ℝ 1 z →
      (∫ x, probeH χ (reg m δ f) x * heat l m w f x) +
        a * (∫ x, priceH l χ (reg m δ f) w z x) ≤
      C * (∫ x, price l χ w x) + A * lOne (err l m χ w f) := by
  obtain ⟨b,u,r⟩ := h.lower
  obtain ⟨B,s,o⟩ := cost l h.diff h.compact c.continuous t
  have kp := v.p
  refine ⟨K/b*(B*M),by positivity,fun m f z i p j e => ?_⟩
  let F := reg m δ f
  let g := mollify m (fun y => w y * f y)
  have d : ContDiff ℝ 1 F := reg_diff m δ i
  have y : ContDiff ℝ 2 g := moll_diff m (moll_mul_int i h.diff.continuous h.compact)
  have q (x) : 0 < F x := v.d.trans_le (reg_range m δ i p j x).1
  have P := probeH_diff c d q
  have t' : HasCompactSupport (probeH χ F) := (sq_compact t).mul_right
  have b1 := angular_ibp l (continuous_const (y := (1:ℝ))) (fun _ _ => rfl)
    P t' (tangent_diff l y)
  simp only [one_mul,twice_tangent l y] at b1
  have b2 : (∫ x, probeH χ (reg m δ f) x * heat l m w f x) =
      ∫ x, -tangent l (probeH χ F) x * tangent l g x := by
    simp only [neg_mul,integral_neg,b1,neg_neg]
    rfl
  have i1 : Integrable (fun x => -tangent l (probeH χ F) x * tangent l g x) :=
    ((tangent_cont l P).neg.mul (tangent_cont l (y.of_le (by decide)))).integrable_of_hasCompactSupport
      (tangent_compact l t').neg.mul_right
  have b3 := field_eq l h c t d e
  have i2 : Integrable (fun x => w x * (2*(χ x*z x)*(χ x*tangent l F x) +
      4*(χ x*z x)*tangent l χ x*F x - (χ x*z x)^2*F x)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have := h.diff.continuous
      have := c.continuous
      have := e.continuous
      have := d.continuous
      have := tangent_cont l c
      have := tangent_cont l d
      fun_prop
    exact h.compact.mul_right
  have i3 := price_int l c t h.diff.continuous
  have i4 := (err_int l m i h.diff.continuous h.compact c.continuous t).abs
  rw [b2,b3,← integral_const_mul,← integral_add i1 (i2.const_mul a),lOne,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add (i3.const_mul _) (i4.const_mul _)]
  refine integral_mono (i1.add (i2.const_mul _)) ((i3.const_mul _).add (i4.const_mul _))
    (fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [probeH_X l c d q]
  by_cases a' : x ∈ tsupport χ
  · have z' : w x * (χ x * tangent l F x) + err l m χ w f x = χ x * tangent l g x := by
      unfold F g err remainder
      rw [reg_X l m δ i]
      ring
    have t0 := exact_scalar (q := χ x * tangent l F x) (t := tangent l χ x) (z := χ x*z x)
      (r := err l m χ w f x) (q x) (u.trans_le (r x a')) v.l v.r
    rw [z',← mul_assoc,neg_mul,mul_assoc a] at t0
    obtain ⟨y1,y2,_⟩ := v.bounds _ (reg_range m δ i p j x)
    refine t0.trans (add_le_add (mul_le_mul_of_nonneg_right y1
      (mul_nonneg (h.nn _) (sq_nonneg _))) ?_)
    rw [mul_assoc (K/b),← sq_abs,sq]
    exact mul_le_mul (div_le_div₀ kp.le y2 u (r x a'))
      (mul_le_mul_of_nonneg_right ((o m i).2 M j x) (abs_nonneg _))
      (by positivity) (by positivity)
  simp [price,err,image_eq_zero_of_notMem_tsupport a',tangent_zero l a']

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
