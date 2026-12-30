import KacLandau.EntropyRootCore
import KacLandau.AppendixNextLocal

/-! # Cubic bound for tubes about the pair diagonals -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


open Appendix.Restart Equilibrium

def ballTest (r : ℝ) (p : Velocity × Velocity) :=
  (Metric.closedBall p.1 r).indicator (fun _ => (1:ℝ)) p.2

def corridor (r : ℝ) (l : Label n) (x : Config n) :=
  if l.1 = l.2.1 then 0 else ballTest r (x l.1,x l.2.1)

theorem ball_int (r : ℝ) : Integrable (ballTest r) (Equilibrium.law.prob.prod Equilibrium.law.prob) := by
  have j : ballTest r = {p : Velocity × Velocity | dist p.2 p.1 ≤ r}.indicator (fun _ => (1:ℝ)) :=
    by ext; simp [ballTest,indicator,Metric.mem_closedBall]
  rw [j]
  exact (integrable_const (1:ℝ)).indicator
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet

def V := Equilibrium.cap * volume.real (Metric.ball (0:Velocity) 1)

theorem ball_bound {r : ℝ} (p : 0 ≤ r) :
    (∫ z, ballTest r z ∂(Equilibrium.law.prob.prod Equilibrium.law.prob)) ≤ V*r^3 := by
  rw [integral_prod _ (ball_int r)]
  have h : (∫ _ : Velocity, V*r^3 ∂Equilibrium.law.prob) = V*r^3 := by simp
  refine (integral_mono (ball_int r).integral_prod_left (integrable_const _) (fun x => ?_)).trans_eq h
  change (∫ y, (Metric.closedBall x r).indicator (fun _ => (1:ℝ)) y ∂Equilibrium.law.prob) ≤ _
  rw [Equilibrium.law.expect]
  rw [show (fun y => Equilibrium.law y * (Metric.closedBall x r).indicator (fun _ => (1:ℝ)) y)
      = (Metric.closedBall x r).indicator Equilibrium.law.val by
    ext y
    by_cases e : y ∈ Metric.closedBall x r <;> simp [e]]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
  have i : IntegrableOn (fun _ : Velocity => Equilibrium.cap) (Metric.closedBall x r) :=
    integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne
  refine (integral_mono Equilibrium.law.int.integrableOn i Equilibrium.bounded).trans_eq ?_
  rw [setIntegral_const,Measure.addHaar_real_closedBall volume x p,smul_eq_mul]
  simp only [V,show Module.finrank ℝ Velocity = 3 by simp [Velocity,Axis]]
  ring


theorem corridor_nn (r : ℝ) (x : Config n) : 0 ≤ corridor r l x := by
  unfold corridor ballTest indicator
  split_ifs <;> norm_num

theorem corridor_hit {r : ℝ} {x : Config n} (a : l.1 ≠ l.2.1)
    (b : ‖rel l x‖ ≤ r) : corridor r l x = 1 := by
  have h : x l.2.1 ∈ Metric.closedBall (x l.1) r := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    exact b
  simp [corridor,a,ballTest,h]

theorem corridor_int (r : ℝ) : Integrable (fun x => gaussianLaw n x * corridor r l x) := by
  apply (gaussianLaw n).expect_int.mp
  unfold corridor
  rw [gaussianLaw,PDF.prob_tensor]
  by_cases h : l.1 = l.2.1
  · simp [h]
  simp only [ite_eq_right h]
  exact (mp_pair Equilibrium.law.prob h).integrable_comp_of_integrable (ball_int r)

theorem corridor_bound {r : ℝ} (p : 0 ≤ r) :
    (∫ x, gaussianLaw n x * corridor r l x) ≤ V*r^3 := by
  rw [← (gaussianLaw n).expect,gaussianLaw,PDF.prob_tensor]
  by_cases h : l.1 = l.2.1
  · have q : 0 ≤ Equilibrium.cap := (Equilibrium.law.nonneg 0).trans (Equilibrium.bounded _)
    simp only [corridor,ite_eq_left h,integral_zero,V]
    positivity
  simp only [corridor,ite_eq_right h]
  exact (mp_int (mp_pair Equilibrium.law.prob h) (ball_int r)).le.trans (ball_bound p)

theorem separate (n : ℕ) :
    ∀ᵐ x : Config n, ∀ l : Label n, l.1 ≠ l.2.1 → 0 < ‖rel l x‖ := by
  rw [ae_all_iff]
  intro l
  have h := corridor_bound l (show (0:ℝ) ≤ 0 by exact le_rfl)
  simp only [zero_pow (by decide : 3 ≠ 0),mul_zero] at h
  have v (x) := mul_nonneg (gauss_pos (n := n) x).le (corridor_nn l 0 x)
  have q := (integral_eq_zero_iff_of_nonneg v (corridor_int l 0)).mp
    (h.antisymm (integral_nonneg v))
  filter_upwards [q] with x hx
  intro e
  by_contra! b
  simp only [Pi.zero_apply,corridor_hit l e b,mul_one] at hx
  exact (gauss_pos x).ne' hx

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
