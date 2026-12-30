import KacLandau.ParabolicCluster
import KacLandau.Forward

/-! # Hilbert trajectories of reversible Markov steps -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {S : Scheme E} {P : PDF E} {M : ℝ}
  (a : Scheme.Start P M) (h : S.Reversible)


def law (m k : ℕ) : PDF E where
  val y := M * S.atStep m k a.test y
  meas := measurable_const.mul (S.atStep m k a.test).meas
  nonneg y := mul_nonneg a.pos.le ((S.atStep m k a.test).nonneg y)
  int := (h.walk_int a.int _ _).const_mul _
  mass := by rw [integral_const_mul,h.mass a.int,a.mass]

theorem law_cap (m k : ℕ) (y : E) : law a h m k y ≤ M :=
  mul_le_of_le_one_right a.pos.le ((S.atStep m k a.test).le_one _)

theorem law_mem (m k : ℕ) : MemLp (law a h m k).val 2 :=
  ((law a h m k).in_l2 (ae_of_all _ (law_cap a h m k))).1

abbrev Space (E : Type*) [MeasureSpace E] := Lp ℝ 2 (volume : Measure E)

def state (m k : ℕ) : Space E := (law_mem a h m k).toLp (law a h m k).val

theorem state_norm (m k : ℕ) : ‖state a h m k‖ ≤ √M := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,state,l2_prod]
  simpa only [sq] using ((law a h m k).in_l2 (ae_of_all _ (law_cap a h m k))).2

theorem state_pair (m i j : ℕ) :
    ⟪state a h m i,state a h m j⟫ =
      M^2 * pair (S.atStep m i a.test).val (S.atStep m j a.test) := by
  rw [state,state,l2_prod,pair,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [law]
  ring

theorem trajectory : Trajectory (state a h) √M := by
  refine ⟨fun m => ⟨⟨_,state_norm a h m⟩,fun i j => ?_⟩,fun m => state_norm a h m _⟩
  rw [state_pair,state_pair]
  exact congrArg (M^2 * ·) (by
    simpa only [Scheme.atStep,Function.iterate_succ_apply'] using
      h.rev m _ (S.atStep m j a.test) (h.walk_int a.int m i))

def index (g : Grid) (m : ℕ) (t : ℝ) := 2 * (double g).count m t

theorem times (g : Grid) {t : ℝ} (p : 0 ≤ t) :
    Tendsto (fun m => g.time m (index g m t)) subnet (𝓝 t) := by
  refine ((double g).time_lim p).congr fun m => ?_
  unfold Grid.time index
  push_cast
  change ((double g).count m t:ℝ) * (2 * g.step m) = _
  ring

theorem even_sample (d : S.Dense) {f : E → ℝ} (i : Integrable f) (w : Test E)
    {t : ℝ} (p : 0 ≤ t) :
    Tendsto (fun m => pair f (S.atStep m (index S.toGrid m t) w))
      subnet (𝓝 (S.value f w t)) := by
  rw [Metric.tendsto_nhds]
  intro δ u
  obtain ⟨C,_,b⟩ := d.modulus i (show 0 < δ/3 by positivity)
  have k := ((times S.toGrid p).sub (S.toGrid.time_lim p)).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at k
  filter_upwards [b.filter_mono subnet_le,k.eventually (gt_mem_nhds (show 0 < δ/3 by positivity)),
    (S.limit i w t).eventually (Metric.ball_mem_nhds _ (show 0 < δ/3 by positivity))]
    with m e y z
  rw [Real.dist_eq]
  refine (abs_sub_le _ (pair f (S.atTime m t w)) _).trans_lt ?_
  rw [Real.dist_eq] at z
  have r := e w (index S.toGrid m t) (S.count m t)
  unfold Scheme.atTime at *
  linarith

end KacLandau.Parabolic
end
