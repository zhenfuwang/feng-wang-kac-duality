import KacLandau.HardInitialBlock
import KacLandau.HardInitialData

/-! # A product datum with a strictly positive inner angular trace -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

/-- The lower bound survives arbitrarily thin inner ramps. It concerns the
actual tensor probability measure, with finite one-particle weighted score
at every exponent and finite joint Fisher information. -/
theorem exists_initial :
    ∃ (P : PDF Velocity) (κ : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧
      (∀ v, P (-v) = P v) ∧ (P.tensor 2).jointFisher ≠ ⊤ ∧ (∀ γ, FiniteFisher γ P) ∧
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ r, κ r ∈ Icc 0 1) ∧
      0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), c ≤ ∫ x, quad κ (innerRamp h) x ∂(P.tensor 2).prob := by
  obtain ⟨P,d,k,ev,f,p,q,n⟩ := packet_law
  let y : Config 2 := ![basis 0,0]
  let κ := shellBump 1
  let W (x : Config 2) := (P.tensor 2 x * A x) * κ (energy x)
  have sp : s y = 1 := by simp [s,z,y]
  have ep : energy y = 1 := by
    simp [energy,total,kinetic,y,Fin.sum_univ_two]
  have ap : A y = 1 := by simp [A,z,y]
  have wp : 0 < W y := by
    have e : κ (energy y) = 1 := κ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,ep]
      norm_num [κ,shellBump])
    unfold W
    rw [ap,e,mul_one,mul_one,PDF.tensor_apply,Fin.prod_univ_two]
    exact mul_pos q p
  have t : Continuous (P.tensor 2).val := by
    change Continuous (fun x : Config 2 => ∏ i, P (x i))
    exact continuous_finsetProd _ fun i _ => d.continuous.comp (continuous_apply i)
  have c : Continuous W := (t.mul A_smooth.continuous).mul (κ.continuous.comp energy_cont)
  have l : HasCompactSupport W := (energy_compact κ.hasCompactSupport).mul_left
  have u (x : Config 2) (b : 1/2 ≤ s x) : 0 ≤ W x := mul_nonneg (n x b) κ.nonneg
  obtain ⟨r,a,b⟩ := inner_trace c l u sp wp
  refine ⟨P,κ,r,d,k,ev,?_,f,κ.contDiff,κ.hasCompactSupport,fun _ => ⟨κ.nonneg,κ.le_one⟩,a,?_⟩
  · obtain ⟨w,g⟩ := f 0
    rw [g.tensor_jointFisher]
    exact ENNReal.ofReal_ne_top
  filter_upwards [b] with h bh
  rw [PDF.expect]
  refine bh.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  unfold W quad
  ring

end KacLandau.Hard
end
