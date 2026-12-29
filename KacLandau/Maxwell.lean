import KacLandau.Gaussian
import KacLandau.Article

/-! # The equilibrium example for the entire interval of interaction exponents

The score is −v, so the flux of the nonlinear equation vanishes pointwise.
The proof uses the actual Landau convolution, including at the Coulomb endpoint.
-/

noncomputable section
open MeasureTheory Finset Filter Set
namespace KacLandau.Equilibrium

theorem moment (g : Velocity → ℝ) (b : Growth g) : Integrable g law.prob :=
  law.expect_int.mpr (profile.rap.mul_growth b).integrable

theorem high (γ : ℝ) : HighMoment γ law :=
  ⟨momentOrder γ + 1,lt_add_one _,moment _ (br_growth _)⟩

theorem fisher (γ : ℝ) : FiniteFisher γ law := by
  refine ⟨fun x i => -x i, fun i => (axis_growth i).cont.neg.measurable, ?_, ?_⟩
  · intro i φ d k
    obtain ⟨_,b⟩ := k.exists_bound_of_continuous d.continuous
    have w := d.continuous_fderiv (by decide)
    obtain ⟨_,u⟩ := (k.fderiv ℝ).exists_bound_of_continuous w
    simpa only [law_dx] using ibp' i profile.diff (d.differentiable (by decide))
      profile.rap (profile.rap_dx i) (Growth.of_bound d.continuous b)
      ((Growth.of_bound w u).apply (basis i))
  · exact moment _ ((br_growth _).mul (growth_sum univ (h := fun i v => (-v i)^2)
      fun i _ => (axis_growth i).neg.pow 2))

theorem mean (i : Axis) : (∫ x, x i ∂law.prob) = 0 := by
  have b : Growth (dx i (fun _ => (1:ℝ))) := by
    simp only [show dx i (fun _ => (1:ℝ)) = _ from funext fun v => dx_const i v 1]
    exact growth_const _
  have j := ibp' i profile.diff (differentiable_const _) profile.rap
    (profile.rap_dx i) (growth_const _) b
  rw [law.expect]
  simpa only [dx_const, mul_zero,integral_zero,law_dx,mul_one,mul_neg,integral_neg,neg_neg]
    using j.symm

theorem variance (i : Axis) : (∫ x, (x i)^2 ∂law.prob) = 1 := by
  have b : Growth (dx i (fun v => v i)) := by
    rw [show dx i (fun v => v i) = _ from funext fun v => dx_axis i i v]
    exact growth_const _
  have j := ibp' i profile.diff (axis_diff i) profile.rap
    (profile.rap_dx i) (axis_growth i) b
  rw [law.expect]
  simpa only [dx_axis, ite_true, law_dx, mul_one, law.mass, mul_neg, neg_mul,
    integral_neg, neg_neg, mul_assoc, sq] using j.symm

theorem normal : NormalEnergy law := by
  have m (i : Axis) : Integrable (fun x : Velocity => (x i)^2) law.prob :=
    moment _ ((axis_growth i).pow 2)
  have e : kinetic = fun x => ∑ i, (x i)^2 := funext kinetic_vec
  constructor
  · rw [e]
    exact integrable_finsetSum _ fun i _ => m i
  · rw [e,integral_finsetSum _ (fun i _ => m i)]
    simp [variance,Axis]

theorem null_vector (γ : ℝ) (z : Velocity) (i : Axis) :
    ∑ j, diffusion γ z i j * z j = 0 := by
  simp only [diffusion, transverse, mul_assoc, ← mul_sum, sub_mul,
    sum_sub_distrib,ite_mul,zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [← sq]
  change ‖z‖^γ * (kinetic z * z i - z i * vecSq z.ofLp) = 0
  rw [kinetic_vec, mul_comm _ (z i), sub_self, mul_zero]

variable {γ T : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1)
include a b

theorem flux_eq_zero (i : Axis) (v : Velocity) : flux γ law.val v i = 0 := by
  have d : Spatial γ law.val := ⟨profile,a,b⟩
  let A (j : Axis) (z : Velocity) := diffusion γ z i j * law (v-z) * dx j law.val v
  let B (j : Axis) (z : Velocity) := diffusion γ z i j * dx j law.val (v-z) * law v
  have p (j) : Integrable (A j) := ((d.ma i j).int profile.rap v).mul_const _
  have q (j) : Integrable (B j) := ((d.ma i j).int (profile.rap_dx j) v).mul_const _
  calc
    _ = ∑ j, ∫ z, A j z - B j z := by
      simp only [flux, ← d.divA v i, sum_mul, A, B, integral_sub (p _) (q _),
        integral_mul_const, sum_sub_distrib, aBar, dA, convolve]
    _ = ∫ z, ∑ j, (A j z - B j z) :=
      (integral_finsetSum univ (fun j _ => (p j).sub (q j))).symm
    _ = 0 := by
      have e (z) : ∑ j, (A j z - B j z) = 0 := by
        calc
          _ = (∑ j, diffusion γ z i j * z j) * (-(law v * law (v-z))) := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            simp only [A,B,law_dx,PiLp.sub_apply]
            ring
          _ = 0 := by rw [null_vector,zero_mul]
      simp only [e, integral_zero]

theorem stationary (v) : landau γ law.val v = 0 := by
  unfold landau
  refine sum_eq_zero fun i _ => ?_
  rw [show (fun x => flux γ law.val x i) = _ from funext (flux_eq_zero a b i), dx_const]

def solution : SmoothSolution γ cap (fun _ => law) (fun _ _ => 0) :=
  ⟨path,a,b,cap_one,ae_of_all _ bounded,
    ae_of_all _ (fun _ => ae_of_all _ bounded),fun _ _ => normal,
    fun _ _ v => (stationary a b v).symm,fun _ _ _ => tendsto_const_nhds⟩

theorem family (p : 0 < T) :
    ∃ F : Ensemble, (∀ n, IntegratedWeak (landauMaster γ n) T (law.tensor n) (F n)) ∧
      UniformChaos T F (fun _ => law) :=
  Article.exists_family (solution a b) (fisher γ) (high γ) p

end KacLandau.Equilibrium
end
