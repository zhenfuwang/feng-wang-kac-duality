import KacLandau.PrintedCoreSeed

/-! # Uniform bounds on a main packet and a correction of mass ε⁸ -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

variable {η P : PDF Velocity} {C ε ρ : ℝ}

def main (R : PDF Velocity) (ε : ℝ) (v : Velocity) := (1-ε^8) * R v

def correction (T : PDF Velocity) (ε : ℝ) (v : Velocity) := ε^8 * T v

theorem packet (k : Kernel η C) (d : Seed P) (Q : PDF Velocity) (r : 0 < ρ)
    (h : ε ∈ Ioc (0:ℝ) 1) (e : ρ^288 = ε^4) :
    Packet ρ ε C (main (conv P η) ε) (correction (conv Q η) ε) := by
  let R := conv P η
  let T := conv Q η
  have c : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 2).trans k.large
  have s : 0 ≤ 1 - ε^8 := sub_nonneg.mpr (pow_le_one₀ h.1.le h.2)
  have t : 1 - ε^8 ≤ 1 := sub_le_self _ (by positivity)
  have a : ContDiff ℝ ∞ R.val := conv_smooth k P
  have b : ContDiff ℝ ∞ T.val := conv_smooth k Q
  have rel (l : List Axis) (bl : l.length ≤ 4) (x) :
      ρ^l.length * |D l (main R ε) x| ≤ C * (main R ε x + ε^4) := by
    unfold main
    rw [D_scale _ a,abs_mul,abs_of_nonneg s,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (conv_rel k P l bl r.le x) s).trans ?_
    rw [e,mul_left_comm,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_left (by positivity) t) _) c
  refine ⟨contDiff_const.mul a,contDiff_const.mul b,
    fun x => mul_nonneg s (R.nonneg _),fun x => mul_nonneg (by positivity) (T.nonneg _),
    fun x => (mul_le_of_le_one_left (R.nonneg _) t).trans (conv_cap k P x),?_,?_,?_,?_,
    fun i j => rel [i,j] (by simp),fun i j l => rel [i,j,l] (by simp),
    fun i j l o => rel [i,j,l,o] (by simp),?_,?_⟩
  · intro v u
    have z : conv P η v = 0 := by
      by_contra nz
      exact u.not_ge ((conv_size k d nz).1.trans k.large)
    rw [main,z,mul_zero]
  · intro v
    rw [correction,mul_comm]
    exact mul_le_mul_of_nonneg_right (conv_cap k Q _) (by positivity)
  · intro i x
    unfold correction
    rw [dx_const_mul i x _ (b.differentiable (by simp)),abs_mul,abs_of_nonneg (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (conv_slope k Q _ _) (by positivity)
  · intro i x
    have y := rel [i] (by simp) x
    rw [List.length_singleton,pow_one] at y
    exact y
  · exact (R.int.const_mul _).fun_add (T.int.const_mul _)
  · change (∫ v, (1 - ε^8) * R v + ε^8 * T v) = 1
    rw [integral_add (R.int.const_mul _) (T.int.const_mul _),integral_const_mul,integral_const_mul,
      R.mass,T.mass]
    ring

end KacLandau.Appendix.Printed.Core
end
