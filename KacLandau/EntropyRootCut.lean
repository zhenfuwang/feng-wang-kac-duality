import KacLandau.EntropyRootWeight

/-! # Invariant smooth localizations for removal of the collision weight -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} (γ : ℝ) (k : ℕ) (l : Label n)

def hole (k : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨radius k ^ 2, (2 * radius k) ^ 2, sq_pos_of_pos (radius_pos k),
    by nlinarith [sq_pos_of_pos (radius_pos k)]⟩

def localize (k : ℕ) (l : Label n) (x : Config n) :=
  cutoff k x * (1 - hole k (‖rel l x‖ ^ 2))

def divide (γ : ℝ) (k : ℕ) (l : Label n) (x : Config n) :=
  localize k l x * inverse γ l x

theorem small {x : Config n} (b : ‖rel l x‖ ≤ radius k) : localize k l x = 0 := by
  have h : hole k (‖rel l x‖^2) = 1 := by
    apply (hole k).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) b 2
  simp [localize,h]

theorem unit (x : Config n) : localize k l x ∈ Icc (0:ℝ) 1 := by
  have p : 0 ≤ cutoff k x := shellCut_nn _ _
  exact ⟨mul_nonneg p (sub_nonneg.mpr (hole k).le_one),
    (mul_le_of_le_one_right p (sub_le_self _ (hole k).nonneg)).trans (shellCut_le _ _)⟩

theorem loc_lim {x : Config n} (h : ‖rel l x‖ ≠ 0) :
    Tendsto (fun j => localize j l x) atTop (𝓝 1) := by
  apply (cutoff_limit x 1).congr'
  have p := lt_of_le_of_ne' (norm_nonneg _) h
  filter_upwards [radius_lim.eventually (gt_mem_nhds (half_pos p))] with m hm
  have a : hole m (‖rel l x‖^2) = 0 := by
    apply (hole m).zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by have := radius_pos m; positivity)
      (show 2 * radius m ≤ ‖rel l x‖ by linarith) 2
  rw [localize,a,sub_zero]

theorem loc_smooth : ContDiff ℝ 1 (localize k l) := by
  have a : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  exact ((cutoff_smooth k).of_le (by decide)).mul
    (contDiff_const.sub ((hole k).contDiff.comp (a.norm_sq ℝ)))

theorem loc_compact : HasCompactSupport (localize k l) := (cutoff_compact k).mul_right

theorem loc_hit (s : ℝ) (x : Config n) :
    localize k l (hit l s x) = localize k l x := by
  simp only [localize,cutoff_hit,norm_rel_hit]

theorem div_smooth : ContDiff ℝ 1 (divide γ k l) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : ‖rel l x‖ = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(rel_cont l).norm.continuousAt.eventually
      (gt_mem_nhds (show ‖rel l x‖ < radius k by rw [h]; exact radius_pos k))] with y hy
    simp only [divide,small k l hy.le,zero_mul]
  have a : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  have b : ContDiffAt ℝ 1 (fullRate γ l) x :=
    ((a.contDiffAt.norm ℝ (norm_ne_zero_iff.mp h)).rpow_const_of_ne h).div_const _
  have t : fullRate γ l x ≠ 0 := (sqrt_pos.mp (weight_pos γ l h)).ne'
  have r : ContDiffAt ℝ 1 (weight γ l) x := b.sqrt t
  refine ((loc_smooth k l).contDiffAt.mul (r.inv (weight_pos γ l h).ne')).congr_of_eventuallyEq ?_
  filter_upwards [(rel_cont l).norm.continuousAt.eventually (eventually_ne_nhds h)] with y hy
  simp only [divide,inverse,ite_eq_right hy,Pi.inv_apply]

theorem div_hit (s : ℝ) (x : Config n) :
    divide γ k l (hit l s x) = divide γ k l x := by
  simp only [divide,loc_hit,inverse,weight,fullRate,norm_rel_hit]

theorem div_compact : HasCompactSupport (divide γ k l) := (loc_compact k l).mul_right

theorem cancel (x : Config n) :
    weight γ l x * divide γ k l x = localize k l x := by
  by_cases h : ‖rel l x‖ = 0
  · simp [divide,small k l (h.le.trans (radius_pos k).le)]
  rw [divide,inverse,ite_eq_right h,mul_left_comm,mul_inv_cancel₀ (weight_pos γ l h).ne',mul_one]

theorem tangent_invariant {b u : Config n → ℝ} (d : ContDiff ℝ 1 b)
    (a : ∀ s x, b (hit l s x) = b x) (c : ContDiff ℝ 1 u) (x : Config n) :
    tangent l (fun y => b y * u y) x = b x * tangent l u x := by
  have z := (d.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hit_deriv l x 0)
  have e : (b ∘ fun t => hit l t x) = fun _ => b x := funext fun t => a t x
  rw [e,show hit l 0 x = x from collide_zero _ _ _ _ _] at z
  have j := z.unique (hasDerivAt_const 0 _)
  simp only [tangent,fderiv_fun_mul (d.differentiable one_ne_zero x)
    (c.differentiable one_ne_zero x),_root_.add_apply,_root_.smul_apply,smul_eq_mul,j,mul_zero,add_zero]

end KacLandau.Barrier.Entropy.Root
end
