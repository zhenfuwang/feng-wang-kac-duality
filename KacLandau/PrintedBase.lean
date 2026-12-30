import KacLandau.PrintedJet
import KacLandau.PrintedFlow
import KacLandau.PrintedEvolution

/-! # A localized score test for mixed core and tail pairs -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open MaxwellMolecules JointFisher

def other (i : Fin 2) : Fin 2 := 1-i

theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

def ballTest (K : ℝ) : ContDiffBump (0 : Velocity) :=
  ⟨max 1 K,max 1 K + 1,zero_lt_one.trans_le (le_max_left _ _),by linarith⟩

def mask (K ε : ℝ) (y : Velocity) :=
  (1 - ballTest K y) * ballTest 2 (ε^2 • y)

def base (p : Velocity → ℝ) (K ε : ℝ) (x : Plane) : Plane :=
  fun i => WithLp.toLp 2 (fun a => -(score p ε a (x i) * mask K ε (x (other i))))

variable {ρ ε A K : ℝ} {p q : Velocity → ℝ}

theorem mask_unit (K ε : ℝ) (y : Velocity) : mask K ε y ∈ Icc (0:ℝ) 1 := by
  have l : 0 ≤ 1 - ballTest K y := sub_nonneg.mpr (ballTest K).le_one
  exact ⟨mul_nonneg l (ballTest 2).nonneg,
    (mul_le_of_le_one_right l (ballTest 2).le_one).trans (sub_le_self _ (ballTest K).nonneg)⟩

theorem mask_one (k : 1 ≤ K) {y : Velocity} (l : K+1 ≤ ‖y‖) (u : ε^2 * ‖y‖ ≤ 2) :
    mask K ε y = 1 := by
  have a : ballTest K y = 0 := (ballTest K).zero_of_le_dist (by
    simpa [ballTest,max_eq_right k] using l)
  have b : ballTest 2 (ε^2 • y) = 1 := (ballTest 2).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall,ballTest,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg ε),show max (1:ℝ) 2 = 2 by norm_num] using u)
  rw [mask,a,b]; norm_num

theorem mask_inner {y : Velocity} (l : ‖y‖ ≤ K) : mask K ε y = 0 := by
  have a : ballTest K y = 1 := (ballTest K).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall,ballTest] using l.trans (le_max_right 1 K))
  rw [mask,a,sub_self,zero_mul]

theorem mask_outer {y : Velocity} (l : 3 ≤ ε^2*‖y‖) : mask K ε y = 0 := by
  have a : ballTest 2 (ε^2 • y) = 0 := (ballTest 2).zero_of_le_dist (by
    simpa [ballTest,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε),
      show (2:ℝ) + 1 = 3 by norm_num] using l)
  rw [mask,a,mul_zero]

theorem Packet.score_away (h : Packet ρ ε A p q) (i : Axis) {x : Velocity}
    (l : A < ‖x‖) : score p ε i x = 0 := by
  have v : p =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds l)] with y hy
    exact h.away y hy
  simp [score,dx,dir,v.fderiv_eq]

end KacLandau.Appendix.Printed
end
