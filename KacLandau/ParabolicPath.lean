import KacLandau.ParabolicGaussian
import KacLandau.TensorTime

/-! # Differentiation in L¹ along the spreading Gaussian -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
open Heat

variable {n : ℕ} {d t ε γ T M : ℝ} {χ : ℝ → ℝ}

def width (ε s : ℝ) := 1 + 2*ε*max s 0

def spread (ε : ℝ) (n : ℕ) (s : ℝ) : Config n → ℝ := K (width ε s)

def flux (ε : ℝ) (n : ℕ) (s : ℝ) (x : Config n) :=
  ε * laplacian (spread ε n s) x

theorem width_pos (p : 0 < ε) (s : ℝ) : 0 < width ε s := by
  unfold width
  positivity

theorem width_cont (ε : ℝ) : Continuous (width ε) := by unfold width; fun_prop

theorem spread_int (p : 0 < ε) (n : ℕ) (s : ℝ) : Integrable (spread ε n s) :=
  kernel_int _ (width_pos p s)

theorem spread_dt (p : 0 < ε) (ht : 0 < t) (x : Config n) :
    HasDerivAt (fun s => spread ε n s x) (flux ε n t x) t := by
  have g := (Entropy.gaussian_solution (n := n) 0 (C n) (t+1) (fun _ => 0)
    p.le).equation t ⟨ht,(lt_add_one _).le⟩ x
  rw [Entropy.gaussian_generator] at g
  have e : flux ε n t x = ε * (K (1+2*ε*t) x *
      (energy x / (1+2*ε*t)^2 - 3 * n / (1+2*ε*t))) := by
    rw [flux,spread,K_lap,width,max_eq_left ht.le]
  rw [e]
  refine g.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [spread,width,max_eq_left (show 0 < s from hs).le]
  rfl

theorem width_mono (p : 0 < ε) : Monotone (width ε) := by
  intro s u e
  unfold width
  gcongr

theorem exp_dom {D : ℝ} (p : 0 < d) (h : d ≤ D) (x : Config n) :
    exp (-(energy x / d)) ≤ exp (-(energy x / D)) :=
  exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (energy_nn x) p h))

theorem spread_dom (p : 0 < ε) (n : ℕ) (T : ℝ) :
    ∃ B : Config n → ℝ, Integrable B ∧
      ∀ s ∈ Icc 0 T, ∀ x, |spread ε n s x| ≤ B x := by
  have c : Continuous (fun s => peak n (width ε s)) := by
    have w := width_cont ε
    unfold peak
    exact continuous_const.mul (continuous_exp.comp
      ((w.log (fun s => (width_pos p s).ne')).const_mul _))
  obtain ⟨A,a⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn c.continuousOn
  have w := width_pos p T
  refine ⟨_, (tail_int n (show 0 < 2 * width ε T by positivity)).const_mul A,
    fun s hs x => ?_⟩
  rw [spread,abs_of_pos (K_pos _ _),K_form]
  have b := (le_abs_self _).trans (a s hs)
  exact mul_le_mul b (exp_dom (mul_pos (by norm_num) (width_pos p s))
    (mul_le_mul_of_nonneg_left (width_mono p hs.2) (by norm_num)) x) (exp_pos _).le
      ((peak_pos _ _).le.trans b)

theorem flux_dom (p : 0 < ε) (n : ℕ) (T : ℝ) :
    ∃ B : Config n → ℝ, Integrable B ∧
      ∀ s ∈ Icc 0 T, ∀ x, |flux ε n s x| ≤ B x := by
  have c : Continuous (fun s => major n (width ε s)) :=
    continuous_iff_continuousAt.mpr fun s => (major_cont n (width_pos p s)).comp
      (width_cont ε).continuousAt
  obtain ⟨A,a⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn c.continuousOn
  have w := width_pos p T
  refine ⟨_, ((tail_int n (show 0 < 4 * width ε T by positivity)).const_mul A).const_mul ε,
    fun s hs x => ?_⟩
  rw [flux,spread,abs_mul,abs_of_pos p]
  have b := (le_abs_self _).trans (a s hs)
  refine mul_le_mul_of_nonneg_left ((lap_major (width_pos p s) x).trans ?_) p.le
  exact mul_le_mul b (exp_dom (mul_pos (by norm_num) (width_pos p s))
    (mul_le_mul_of_nonneg_left (width_mono p hs.2) (by norm_num)) x) (exp_pos _).le
      ((major_pos _ (width_pos p s)).le.trans b)


theorem spread_l1 (p : 0 < ε) (n : ℕ) (T : ℝ) :
    L1ContinuousOn (spread ε n) (Icc 0 T) := by
  obtain ⟨B,b,h⟩ := spread_dom p n T
  intro t ht
  unfold lOne
  conv_rhs => rw [← integral_zero (Config n) ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun s => ((spread_int p n s).sub (spread_int p n t)).abs.1) ?_ (b.add b) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine ae_of_all _ fun x => ?_
    rw [Pi.sub_apply,norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (h _ hs _) (h _ ht _))
  refine ae_of_all _ fun x => ?_
  have c : Continuous (fun s => spread ε n s x) := by
    have g := width_cont ε
    have e (s : ℝ) : width ε s ≠ 0 := (width_pos p s).ne'
    simp only [spread,K,Entropy.gaussian]
    exact continuous_const.mul (continuous_exp.comp (((g.log e).const_mul _).sub
      (continuous_const.div (g.const_mul 2) (fun s => mul_ne_zero (by norm_num) (e s)))))
  simpa using ((c.continuousWithinAt (x := t) (s := Icc 0 T)).tendsto.sub_const
    (spread ε n t x)).abs

theorem spread_l1_deriv (p : 0 < ε) (n : ℕ) (ht : t ∈ Ioo 0 T) :
    L1DerivAt (spread ε n) (flux ε n t) t := by
  obtain ⟨B,b,h⟩ := flux_dom p n T
  have j : Integrable (flux ε n t) :=
    b.mono' (((laplacian_cont (K_smooth (width ε t))).const_mul ε).aestronglyMeasurable)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h t (Ioo_subset_Icc_self ht) x))
  exact lOne_deriv_of_bound (spread_int p n) j (Ioo_mem_nhds ht.1 ht.2) (convex_Ioo _ _)
    (fun _ hs => spread_dt p hs.1) b (fun _ hs => h _ (Ioo_subset_Icc_self hs))

end KacLandau.Barrier.ViscousWalk
end
