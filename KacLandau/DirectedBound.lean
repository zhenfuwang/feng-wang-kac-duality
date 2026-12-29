import KacLandau.DirectedKernel
import KacLandau.PairEstimate

/-!
# The extra Hessian term in the ordered kernel

The singular drift has already been estimated in `Horizon.cost_integrable`.
To recover the ordered kernel, it suffices to treat a single second derivative
term. Its square costs at most |v-w|^(2γ+4), which is locally integrable even
when γ = -3. The regularized Hessian estimate supplies a uniform time bound.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

namespace Offset

variable (b : Offset) (γ : ℝ) (P : PDF Velocity)

/-- Only the denominator of the Hessian term is regularized. -/
def directedCost (z : Velocity × Velocity) :=
  P z.1 * P z.2 * (directedHessian γ P z / b.g P z.1) ^ 2

theorem directedCost_nn (z) : 0 ≤ b.directedCost γ P z :=
  mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (sq_nonneg _)

variable {P} (h : Profile P.val)
include h

theorem directedCost_meas : Measurable (b.directedCost γ P) := by
  have d (i j) := (h.hess i j).cont.measurable
  unfold directedCost directedHessian contract g
  fun_prop

theorem directedCost_le (z : Velocity × Velocity) :
    b.directedCost γ P z ≤ 72 * bulk γ P (b.diss P) z := by
  have q := pairPower_nn γ (z.1-z.2)
  have r : (directedHessian γ P z / b.g P z.1)^2 ≤
      72 * pairPower γ (z.1-z.2) * b.rate P z.1 := by
    rw [div_pow,div_le_iff₀ (pow_pos (b.g_pos P z.1) 2)]
    refine (sq_contract (diffusion_sq γ (z.1-z.2)) (hess P.val z.1)).trans ?_
    refine (mul_le_mul_of_nonneg_left (b.hess_sq h z.1) (by positivity)).trans ?_
    unfold rate
    linarith only [mul_nonneg (mul_nonneg q (sq_nonneg (b.g P z.1))) (b.S_nn P z.1)]
  refine (mul_le_mul_of_nonneg_left r (mul_nonneg (P.nonneg _) (P.nonneg _))).trans ?_
  unfold bulk
  linarith only [mul_le_mul_of_nonneg_right (b.rate_diss P z.1) (mul_nonneg (P.nonneg z.2) q)]

variable {γ} {M N : ℝ}

theorem directedCost_bound (s : Slice γ M N P) :
    Integrable (b.directedCost γ P) ∧
      (∫ z, b.directedCost γ P z) ≤ (72 * powerConst M N) * b.amount γ P := by
  obtain ⟨i,k⟩ := s.bulk_int b h
  have d := i.const_mul 72
  have u : Integrable (b.directedCost γ P) :=
    d.mono_nonneg (b.directedCost_meas γ h).aestronglyMeasurable
      (ae_of_all _ (b.directedCost_nn _ _)) (ae_of_all _ (b.directedCost_le γ h))
  refine ⟨u,(integral_mono u d (b.directedCost_le γ h)).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by norm_num)

end Offset

variable {γ T M N : ℝ} {f : Curve} {a : ScalarField}

theorem Regular.directedCost_meas (h : Regular f a) (b : Offset) (γ T : ℝ) :
    AEStronglyMeasurable
      (fun z : ℝ × (Velocity × Velocity) => b.directedCost γ (f z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  refine positive_meas (u := fun t => b.directedCost γ (f t)) ?_
    (fun _ p => b.directedCost_meas γ (h.profile p)) T volume
  intro t ht z
  have d (i j) := (h.time_hess i j).time t ht z.1
  have e (v) := h.rap.time t ht v
  have c : ContinuousAt (fun s => directedHessian γ (f s) z) t := by
    unfold directedHessian contract
    fun_prop
  exact ((e z.1).mul (e z.2)).mul
    ((c.div ((e z.1).add continuousAt_const) (b.g_pos (f t) z.1).ne').pow 2)

theorem Horizon.directedRatio_integrable (h : Horizon γ T M N f a)
    (p : 0 < T) (u : FiniteFisher γ (f 0)) :
    Integrable (fun z : ℝ × (Velocity × Velocity) =>
      f z.1 z.2.1 * f z.1 z.2.2 * directedRatio γ (f z.1) z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  obtain ⟨E,_,d⟩ := h.full p u
  let b : ℕ → Offset := fun n => ⟨shrink n,shrink_pos n⟩
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let X (n : ℕ) (z : ℝ × (Velocity × Velocity)) := (b n).directedCost γ (f z.1) z.2
  have k (n) : Integrable (X n) (μ.prod volume) ∧
      (∫ z, X n z ∂μ.prod volume) ≤ (72 * powerConst M N) * E := by
    have y := prod_bound (h.ref.directedCost_meas (b n) γ T)
      (fun _ => (b n).directedCost_nn _ _ _)
      (Integrable.const_mul (d (b n)).1 (72 * powerConst M N))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        (b n).directedCost_bound (h.ref.profile hs.1) (h.slice ⟨hs.1.le,hs.2⟩))
    refine ⟨y.1,y.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (d _).2
      (mul_nonneg (by norm_num) (zero_le_one.trans (powerConst_ge h.one h.mom.one)))
  refine (integral_limit_bound (u := X) (ae_of_all _ fun z => ?_) (fun n => (k n).1)
    (fun n => ae_of_all _ fun _ => (b n).directedCost_nn _ _ _) (fun n => (k n).2)).1
  by_cases hz : f z.1 z.2.1 = 0
  · simp only [X,Offset.directedCost,hz,zero_mul]
    exact tendsto_const_nhds
  have e := Offset.g_lim (u := b) shrink_lim (f z.1) z.2.1
  exact (((tendsto_const_nhds (x := directedHessian γ (f z.1) z.2)).div e hz).pow 2).const_mul _

end KacLandau
end
