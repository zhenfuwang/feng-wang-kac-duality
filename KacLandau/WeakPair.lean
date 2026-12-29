import KacLandau.WeakPartial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairing weak derivatives by translation

For each coordinate, translate one factor of an L² pairing. Approximation
of the other factor in L² gives uniform convergence of the pairing and its
derivative. This proves integration by parts for two weakly differentiable
functions without assuming either of them is a smooth test.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace KacLandau.WeakPair

variable {u v g ψ : Velocity → ℝ} {i : Axis}

def cross (i : Axis) (u v : Velocity → ℝ) (t : ℝ) :=
  ∫ x, u (x + t • basis i) * v x

theorem shifted (t : ℝ) :
    cross i u v t = ∫ x, u x * v (x - t • basis i) := by
  rw [← integral_add_right_eq_self (fun x => u x * v (x - t • basis i)) (t • basis i)]
  simp only [cross,add_sub_cancel_right]

theorem holder (a : MemLp u 2) (b : MemLp v 2) :
    ‖∫ x, u x * v x‖ ≤ (eLpNorm u 2).toReal * (eLpNorm v 2).toReal := by
  have j := norm_inner_le_norm (𝕜 := ℝ) (a.toLp u) (b.toLp v)
  rw [L2.inner_def,Lp.norm_toLp,Lp.norm_toLp] at j
  refine le_trans (le_of_eq (congrArg norm (integral_congr_ae ?_))) j
  filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with x h k
  rw [h,k,Real.inner_apply]

theorem cross_limit (i : Axis) (a : MemLp u 2) (b : MemLp v 2)
    {w : ℕ → Velocity → ℝ} {ε : ℕ → ℝ}
    (m : ∀ n, MemLp (w n) 2) (e : ∀ n, 0 < ε n) (l : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, eLpNorm (v - w n) 2 ≤ ENNReal.ofReal (ε n)) :
    TendstoUniformly (fun n => cross i u (w n)) (cross i u v) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro r hr
  have j := l.const_mul (eLpNorm u 2).toReal
  rw [mul_zero] at j
  filter_upwards [j.eventually (gt_mem_nhds hr)] with n hn
  intro t
  let f := fun x => x + t • basis i
  have p : MeasurePreserving f := measurePreserving_add_right volume _
  have d := a.comp_measurePreserving p
  have s := holder d (b.sub (m n))
  rw [eLpNorm_comp_measurePreserving a.1 p] at s
  have q := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n)).trans_eq
    (ENNReal.toReal_ofReal (e n).le)
  erw [dist_eq_norm,cross,cross,← integral_sub (d.integrable_mul b) (d.integrable_mul (m n))]
  simp only [Pi.sub_apply,mul_sub] at s
  exact (s.trans (mul_le_mul_of_nonneg_left q ENNReal.toReal_nonneg)).trans_lt hn

theorem dx_bound (i : Axis) (d : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    Continuous (dx i ψ) ∧ ∃ B : ℝ, ∀ x, ‖dx i ψ x‖ ≤ B := by
  have c := d.continuous_fderiv (by decide)
  obtain ⟨B,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous c
  exact ⟨c.clm_apply continuous_const,_,fun x =>
    ((fderiv ℝ ψ x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (b x)
      (norm_nonneg (basis i)))⟩

theorem smooth_right (h : WeakPartial i u g) (a : Integrable u)
    (d : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) (t : ℝ) :
    HasDerivAt (cross i u ψ) (cross i g ψ t) t := by
  let F (s : ℝ) (x : Velocity) := u x * ψ (x - s • basis i)
  let D (s : ℝ) (x : Velocity) := u x * (-dx i ψ (x - s • basis i))
  have e := d.differentiable one_ne_zero
  have j (x) (s : ℝ) : HasDerivAt (fun r => F r x) (D s x) s := by
    have v := (((hasDerivAt_id' s).smul_const (basis i)).const_sub x)
    have m := ((e _).hasFDerivAt.comp_hasDerivAt s v).const_mul (u x)
    simpa only [Function.comp_def,one_smul,map_neg,dx,dir,F,D] using m
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous d.continuous
  obtain ⟨c,C,l⟩ := dx_bound i d k
  have j₀ (s : ℝ) : Integrable (F s) :=
    a.mul_bdd (show Continuous (fun x => ψ (x - s • basis i)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => b _)
  have j₁ (s : ℝ) : Integrable (D s) :=
    a.mul_bdd (show Continuous (fun x => -dx i ψ (x - s • basis i)) by
      fun_prop).aestronglyMeasurable (ae_of_all _ fun x => (norm_neg _).le.trans (l _))
  have q := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 t)
    (Eventually.of_forall fun s => (j₀ s).1) (j₀ t) (j₁ t).1 (ae_of_all _ fun x s _ => by
      dsimp only [D]
      rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left (l _) (norm_nonneg _))
    (a.norm.mul_const C) (ae_of_all _ fun x s _ => j x s)).2
  have w : ContDiff ℝ 1 (fun x => ψ (x - t • basis i)) := by fun_prop
  have z := h _ w (k.comp_homeomorph (Homeomorph.subRight _))
  have y (x) : dx i (fun x => ψ (x - t • basis i)) x = dx i ψ (x - t • basis i) := by
    have s := (e _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (t • basis i))
    exact congrArg (fun L : Velocity →L[ℝ] ℝ => L (basis i)) s.fderiv
  simp only [y] at z
  have m : (∫ x, D t x) = cross i g ψ t := by simp only [D,mul_neg,integral_neg,z,neg_neg,shifted]
  rw [← m,show cross i u ψ = _ from funext fun s => shifted (i := i) (u := u) (v := ψ) s]
  exact q

theorem deriv (h : WeakPartial i u g) (a : Integrable u)
    (b : MemLp u 2) (d : MemLp g 2) (c : MemLp v 2) (t : ℝ) :
    HasDerivAt (cross i u v) (cross i g v t) t := by
  obtain ⟨ε,_,e,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose w k q j using fun n => MemLp.exist_eLpNorm_sub_le
    (by simp) (by norm_num) c (e n)
  have m (n) := (q n).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (k n)
  exact hasDerivAt_of_tendstoUniformly (cross_limit i d c m e l j)
    (Eventually.of_forall fun n => smooth_right h a ((q n).of_le (by norm_cast)) (k n))
    (cross_limit i b c m e l j).tendsto_at t

theorem by_parts {r : Velocity → ℝ} (h : WeakPartial i u g) (j : WeakPartial i v r)
    (a : Integrable u) (k : Integrable v) (b : MemLp u 2) (d : MemLp g 2)
    (c : MemLp v 2) (m : MemLp r 2) :
    (∫ x, g x * v x) = -∫ x, u x * r x := by
  have w : (cross i v u ∘ Neg.neg) = cross i u v := by
    funext s
    simp only [Function.comp_apply, shifted (i := i) (u := v),neg_smul,sub_neg_eq_add]
    unfold cross
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have y := (deriv j k c m b (-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).neg)
  rw [w] at y
  have z := (deriv h a b d c 0).unique y
  simpa only [cross,neg_zero,zero_smul,add_zero,mul_neg,mul_one,neg_one_mul,mul_comm] using z

end KacLandau.WeakPair
end
