import KacLandau.ParabolicSpatial

/-! # The heat equation and decay away from the diagonal -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}


def major (n : ℕ) (d : ℝ) := peak n d * (4*exp (-1)+3*n) / d

theorem major_pos (n : ℕ) (p : 0 < d) : 0 < major n d := by
  have := peak_pos n d
  unfold major
  positivity

theorem major_cont (n : ℕ) (p : 0 < d) : ContinuousAt (major n) d := by
  unfold major peak
  fun_prop (disch := exact p.ne')

theorem lap_major (p : 0 < d) (x : Config n) :
    |laplacian (K d) x| ≤ major n d * exp (-(energy x / (4*d))) := by
  let r := energy x / (4*d)
  have a : 0 ≤ r := div_nonneg (energy_nn x) (by positivity)
  have e : energy x / (2*d) = r+r := by unfold r; field_simp; ring
  have b : energy x / d^2 - 3*n/d = (4*r-3*n)/d := by unfold r; field_simp
  rw [K_lap,b,abs_mul,abs_of_pos (K_pos d x),K_form,e,neg_add,exp_add,abs_div,abs_of_pos p]
  have h : exp (-r) * |4*r-3*n| ≤ 4*exp (-1)+3*n := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_pos _).le).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*r),abs_of_nonneg (by positivity : 0 ≤ 3*(n:ℝ))]
    have t := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr a))
      (show (0:ℝ) ≤ 3*n by positivity)
    linarith [mul_exp_neg_le_exp_neg_one r]
  have := peak_pos n d
  calc
    _ = (peak n d * exp (-r) / d) * (exp (-r) * |4*r-3*n|) := by ring
    _ ≤ (peak n d * exp (-r) / d) * (4*exp (-1)+3*n) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold r major; ring

theorem lap_bdd (p : 0 < d) (x : Config n) : ‖laplacian (K d) x‖ ≤ major n d := by
  rw [norm_eq_abs]
  exact (lap_major p x).trans (mul_le_of_le_one_right (major_pos n p).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (energy_nn _) (by positivity)))))

theorem off_diagonal (n : ℕ) :
    Tendsto (fun d => major n d * exp (-(1 / (4*d)))) (𝓝[>] 0) (𝓝 0) := by
  have a := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((3:ℝ)*n/2+1) (1/4) (by norm_num)).comp tendsto_inv_nhdsGT_zero).const_mul
    (C n * (4*exp (-1)+3*n))
  rw [mul_zero] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have b : 0 < d := hd
  simp only [Function.comp_apply,major,peak,Real.rpow_add (inv_pos.mpr b)]
  rw [Real.rpow_one,Real.rpow_def_of_pos (inv_pos.mpr b),Real.log_inv]
  ring_nf

theorem K_dt (p : 0 < ε) (ht : 0 < t) (x : Config n) :
    HasDerivAt (fun s => K (2*ε*s) x) (ε * laplacian (K (2*ε*t)) x) t := by
  rw [K_lap]
  have b := (hasDerivAt_id' t).const_mul (2*ε)
  have z : 0 < 2*ε*t := by positivity
  have w := (hasDerivAt_const t (energy x)).div (b.const_mul 2)
    (mul_pos (by norm_num) z).ne'
  convert! ((((b.log z.ne').const_mul (-(3*n/2 : ℝ))).sub w).exp.const_mul (C n)) using 1
  simp only [K,gaussian,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

theorem lap_kernel_cont {q : ℝ × Config n} (p : 0 < q.1) :
    ContinuousAt (fun y : ℝ × Config n => laplacian (K y.1) y.2) q := by
  simp only [K_lap]
  simp only [K,gaussian]
  fun_prop (disch := first | exact p.ne' | positivity)

theorem lap_int (p : 0 < d) (i : Integrable f) (x : Config n) :
    Integrable (fun y => f y * laplacian (K d) (x-y)) :=
  spread_int i (laplacian_cont (K_smooth d)) (lap_bdd p) x

theorem lap_pos_cont (i : Integrable f) (q : ℝ × Config n) (p : 0 < q.1) :
    ContinuousAt (fun y : ℝ × Config n => laplacian (heat y.1 f) y.2) q := by
  have e : ∀ᶠ u in 𝓝 q, 0 < u.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds p)
  have z : ∀ᶠ u in 𝓝 q, major n u.1 < major n q.1+1 :=
    ((major_cont n p).comp continuous_fst.continuousAt).eventually (gt_mem_nhds (lt_add_one _))
  have a : ContinuousAt
      (fun u : ℝ × Config n => ∫ y, f y * laplacian (K u.1) (u.2-y)) q := by
    refine continuousAt_of_dominated (e.mono fun u hu => (lap_int hu i u.2).1)
      ((e.and z).mono fun u hu => ae_of_all _ fun y => ?_)
      (i.norm.mul_const (major n q.1+1)) (ae_of_all _ fun y => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((lap_bdd hu.1 _).trans hu.2.le) (norm_nonneg _)
    have b : ContinuousAt (fun u : ℝ × Config n => (u.1,u.2-y)) q := by fun_prop
    have k : ContinuousAt (fun u : ℝ × Config n => laplacian (K u.1) (u.2-y)) q :=
      ContinuousAt.comp (f := fun u : ℝ × Config n => (u.1,u.2-y))
        (lap_kernel_cont (q := (q.1,q.2-y)) p) b
    exact continuousAt_const.mul k
  exact a.congr (e.mono fun u hu => (lap_repr hu i u.2).symm)

theorem heat_dt (p : 0 < ε) (ht : 0 < t) (i : Integrable f) (x : Config n) :
    HasDerivAt (fun s => heat (2*ε*s) f x) (ε * laplacian (heat (2*ε*t) f) x) t := by
  have a : 0 < 2*ε*t := by positivity
  have c : Continuous (fun s : ℝ => 2*ε*s) := by fun_prop
  have e := (major_cont n a).comp (c.continuousAt (x := t))
  let B := major n (2*ε*t)+1
  let S := {s : ℝ | 0 < s ∧ major n (2*ε*s) < B}
  have z : S ∈ 𝓝 t := inter_mem (Ioi_mem_nhds ht) (e.eventually (gt_mem_nhds (lt_add_one _)))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => f y * K (2*ε*s) (x-y))
    (F' := fun s y => f y * (ε * laplacian (K (2*ε*s)) (x-y))) z
    (Eventually.of_forall fun s => i.1.mul
      ((K_smooth _).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (spread_int i (K_smooth _).continuous (K_le a) x)
    (i.1.mul (aestronglyMeasurable_const.mul ((laplacian_cont (K_smooth (2*ε*t))).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (ae_of_all _ fun y s hs => by
      rw [norm_mul,norm_mul]
      have b : 0 < s := hs.1
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((lap_bdd (by positivity : 0 < 2*ε*s) _).trans hs.2.le) (norm_nonneg _)) (norm_nonneg _))
    (i.norm.mul_const (‖ε‖*B)) (ae_of_all _ fun y s hs =>
      (K_dt p hs.1 _).const_mul (f y))).2
  rw [lap_repr a i,← integral_const_mul]
  simp_rw [mul_left_comm (f _) ε] at h
  exact h.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds ht) fun s hs =>
    convolution (mul_pos (mul_pos (by norm_num) p) hs) f x)

end KacLandau.Barrier.Heat
end
