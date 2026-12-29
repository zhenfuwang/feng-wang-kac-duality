import KacLandau.EntropyBalance

/-!
# Smooth recovery fields for the angular entropy production

A compact spatial cutoff and a smooth exclusion around the collision
diagonal localize each angular logarithmic derivative. Both restrictions
disappear in the limit, while the square completion remains nonnegative.
-/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ : ℝ} {χ : ℝ → ℝ} {g : PDF (Config n)}

structure SmoothPositive (g : PDF (Config n)) : Prop where
  smooth : ContDiff ℝ 2 g.val
  pos : ∀ x, 0 < g x

structure SmoothLaw (γ : ℝ) (g : PDF (Config n)) : Prop extends SmoothPositive g where
  finite : ∀ l, Integrable (square l (fullRate γ l) g.val)

def fisher (γ : ℝ) (g : PDF (Config n)) :=
  ∑ l, ∫ x, square l (fullRate γ l) g.val x

theorem full_nn (γ : ℝ) (l : Label n) (x : Config n) :
    0 ≤ fullRate γ l x := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)

theorem fisher_nn (γ : ℝ) (g : PDF (Config n)) : 0 ≤ fisher γ g :=
  sum_nonneg fun _ _ => integral_nonneg fun x =>
    div_nonneg (mul_nonneg (full_nn _ _ _) (sq_nonneg _)) (g.nonneg x)

def avoid (k : ℕ) : ContDiffBump (0 : Velocity) :=
  ⟨radius k,2*radius k,radius_pos k,by linarith [radius_pos k]⟩

def mask (k : ℕ) (l : Label n) (x : Config n) :=
  cutoff k x * (1 - avoid k (rel l x))

theorem mask_unit (k : ℕ) (l : Label n) (x : Config n) :
    mask k l x ∈ Icc (0:ℝ) 1 := by
  have p : 0 ≤ cutoff k x := shellCut_nn _ _
  refine ⟨mul_nonneg p (sub_nonneg.mpr (avoid k).le_one),?_⟩
  exact (mul_le_of_le_one_right p (sub_le_self _ (avoid k).nonneg)).trans (shellCut_le _ _)

theorem mask_lim (l : Label n) {x : Config n} (p : 0 < ‖rel l x‖) :
    Tendsto (fun k => mask k l x) atTop (𝓝 1) := by
  apply (cutoff_limit x 1).congr'
  filter_upwards [radius_lim.eventually (gt_mem_nhds (half_pos p))] with m hm
  have q : avoid m (rel l x) = 0 := by
    apply (avoid m).zero_of_le_dist
    rw [dist_zero_right]
    change 2 * radius m ≤ _
    linarith
  rw [mask,q,sub_zero]

theorem mask_smooth (k : ℕ) (l : Label n) : ContDiff ℝ 1 (mask k l) := by
  have a : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  exact ((cutoff_smooth k).of_le (by decide)).mul
    (contDiff_const.sub ((avoid k).contDiff.comp a))

theorem firstV_smooth (l : Label n) : ContDiff ℝ 1 (firstV l) := by
  have a : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  exact (kick _ _).contDiff.comp (((spinCLM l.2.2.1 l.2.2.2).contDiff.comp a).const_smul (1/2:ℝ))

def recovery (a : SmoothPositive g) (k : ℕ) : Field n k where
  val l x := mask k l x * (tangent l g.val x / g x)
  smooth l := (mask_smooth k l).mul (((a.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply
    (firstV_smooth l)).div (a.smooth.of_le (by decide)) (fun x => (a.pos x).ne'))
  compact _ := (cutoff_compact k).mul_right.mul_right
  away l := by
    have q : IsClosed {x | radius k ≤ ‖rel l x‖} :=
      isClosed_le continuous_const (rel_cont l).norm
    refine fun x hx => closure_minimal (s := Function.support
      (fun y => mask k l y * (tangent l g.val y / g y))) ?_ q hx
    intro y hy
    change radius k ≤ ‖rel l y‖
    by_contra! b
    have z : avoid k (rel l y) = 1 :=
      (avoid k).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact b.le)
    exact hy (by simp [mask,z])

theorem SmoothLaw.truncated (a : SmoothLaw γ g) (c : Cut χ) (m : ℕ) :
    Regular γ (radius m) χ g ∧ production γ (radius m) χ g ≤ fisher γ g := by
  have k (l : Label n) (x : Config n) :
      square l (rate γ (radius m) χ l) g.val x ≤ square l (fullRate γ l) g.val x := by
    apply div_le_div_of_nonneg_right _ (g.nonneg x)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left
      (Real.rpow_nonneg (norm_nonneg _) _) (c.unit _).2) (Nat.cast_nonneg _)
  have d := a.smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have i (l : Label n) : Integrable (square l (rate γ (radius m) χ l) g.val) :=
    (a.finite l).mono_nonneg ((((rate_cont γ (radius_pos m) c.cont c.near l).mul
      ((tangent_cont l d).pow 2)).div a.smooth.continuous
      (fun x => (a.pos x).ne')).aestronglyMeasurable)
      (ae_of_all _ fun x => square_nn c γ _ l (g.nonneg x)) (ae_of_all _ (k l))
  exact ⟨⟨d,a.pos,i⟩,sum_le_sum fun l _ => integral_mono (i l) (a.finite l) (k l)⟩

theorem Field.le_fisher (u : Field n k) (a : SmoothLaw γ g) (c : Cut χ) :
    (∫ x, u.cost γ x ∂g.prob) ≤ fisher γ g := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  obtain ⟨r,q⟩ := a.truncated c m
  exact (u.le c hm r).trans q

end KacLandau.Barrier.Entropy
end
