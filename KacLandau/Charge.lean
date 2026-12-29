import KacLandau.ScaledPower

/-! # Controlling the divergence of the drift at the Coulomb endpoint

Test the nonnegative regularized charge against a fixed strictly positive
weight. A single integration by parts gives a uniform bound, without
differentiating a singular power at zero or discarding its atomic part.
-/

noncomputable section
open MeasureTheory Finset Set Filter
open scoped Topology
namespace KacLandau

def chi := br (-10)

theorem chi_eq (v) : chi v = 1 / size v ^ 5 := by
  rw [chi,br,show (-10:ℝ)/2 = -((5:ℕ):ℝ) by norm_num,Real.rpow_neg (size_pos _).le,
    Real.rpow_natCast,one_div]

theorem chi_pos (v) : 0 < chi v := br_pos _ _

theorem chi_lower {z : Velocity} (h : ‖z‖ < 1) : 1 ≤ 32 * chi z := by
  have a : size z ≤ 2 := by unfold size kinetic; nlinarith [norm_nonneg z]
  rw [chi_eq,← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (size_pos _) _),one_mul]
  exact (pow_le_pow_left₀ (size_pos _).le a 5).trans_eq (by norm_num)

theorem dx_chi (i : Axis) (z) : |dx i chi z| ≤ 10 * chi z := by
  rw [chi,dx_br,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 10),
    abs_of_pos (br_pos _ _),br_sub,br_two,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [div_mul_eq_mul_div,div_le_iff₀ (size_pos z)]
  exact mul_le_mul_of_nonneg_left ((axis_bound z i).trans (norm_le_size _)) (br_pos _ _).le

theorem Mild.chi_int {K : Velocity → ℝ} (a : Mild K) :
    Integrable (fun z => K z * chi z) := by
  refine a.weighted.mono' (a.meas.mul (br_cont (-10)).measurable).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (chi_pos _),chi_eq,← mul_div_assoc,mul_one]

def chargeConst := 60 * ∫ z, rough z * chi z

theorem chargeConst_nn : 0 ≤ chargeConst :=
  mul_nonneg (by norm_num) (integral_nonneg fun z => mul_nonneg (rough_pos z).le (chi_pos z).le)

variable {γ ε : ℝ}

theorem regB_chi (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1) (i : Axis) :
    Integrable (fun z => regB γ ε i z * dx i chi z) ∧
    (∫ z, regB γ ε i z * dx i chi z) ≤ 20 * ∫ z, rough z * chi z := by
  have m : Measurable (dx i chi) := by
    have u : dx i chi = fun z => -10 * br (-10-2) z * z i := funext (dx_br _ _)
    rw [u]
    fun_prop
  have b (z) : ‖regB γ ε i z * dx i chi z‖ ≤ 20 * (rough z * chi z) := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (regB_le _ _ l r e.le a) (dx_chi _ _) (abs_nonneg _)
      (mul_nonneg (by norm_num) (rough_pos _).le)).trans_eq (by ring)
  have k := rough_mild.chi_int.const_mul 20
  have j := k.mono' (((regB_diff i γ e).continuous.measurable.mul m).aestronglyMeasurable)
    (ae_of_all _ b)
  refine ⟨j,?_⟩
  rw [← integral_const_mul]
  exact integral_mono j k fun z => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (b z))

theorem charge_chi (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1) :
    Integrable (fun z => charge γ ε z * chi z) ∧
    (∫ z, charge γ ε z * chi z) ≤ chargeConst := by
  have b (i) := (dx_regB_mild i i l r e a).chi_int
  have eq : (fun z => charge γ ε z * chi z) =
      fun z => ∑ i, -(dx i (regB γ ε i) z * chi z) := by
    funext z
    rw [sum_neg_distrib,← sum_mul,div_regB _ _ e,neg_mul,neg_neg]
  rw [eq]
  have j (i) : Integrable (fun z => -(dx i (regB γ ε i) z * chi z)) := (b i).neg
  refine ⟨integrable_finsetSum _ (fun i _ => j i),?_⟩
  rw [integral_finsetSum _ (fun i _ => j i)]
  have k (i : Axis) : (∫ z, -(dx i (regB γ ε i) z * chi z)) ≤ 20 * ∫ z, rough z * chi z := by
    rw [integral_neg,← dx_ibp i (g := chi) (regB_diff _ _ e) (br_diff _) (b i)
      (regB_chi l r e a i).1 (regB_mild _ l r e.le a).chi_int]
    exact (regB_chi l r e a i).2
  refine (sum_le_sum (s := univ) (fun i _ => k i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,chargeConst]
  simp only [Axis,Fintype.card_fin]
  push_cast
  ring

theorem charge_far (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1)
    {z} (b : 1 ≤ ‖z‖) :
    charge γ ε z ≤ 8 * br (max γ 0) z := by
  refine (charge_bounds z l r e).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases le_total γ 0 with h|h
  · rw [max_eq_right h,br_zero]
    exact (Real.rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ kinetic z + ε from (one_le_pow₀ b).trans (le_add_of_nonneg_right e.le))
        (by linarith : γ/2 ≤ 0))
  rw [max_eq_left h]
  exact pot_nonneg h e.le a _

theorem lim_charge {f : Velocity → ℝ} (h : Spatial γ f) (v : Velocity) :
    Tendsto (fun ε => convolve (charge γ ε) f v) (𝓝[>] 0) (𝓝 (-cBar γ f v)) := by
  have b := tendsto_finsetSum univ (fun i _ => limB v i h.lower h.upper (h.rap_dx i))
  refine b.neg.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε e
  simp only [regB_ibp v _ _ h.lower h.upper e.1 e.2 h.rap (h.rap_dx _) h.diff]
  rw [convolve_sum v univ (fun i _ => dx_regB_mild i i h.lower h.upper e.1 e.2) h.rap]
  simp only [div_regB _ _ e.1,convolve,neg_mul,integral_neg,neg_neg]

def chargeBudget (M L : ℝ) := 32 * M * chargeConst + 64 * L

theorem chargeBudget_ge {M L : ℝ} (m : 1 ≤ M) (u : 1 ≤ L) : 1 ≤ chargeBudget M L := by
  have := chargeConst_nn
  unfold chargeBudget
  nlinarith

namespace Slice

variable {M L : ℝ} {P : PDF Velocity} (h : Slice γ M L P) (v : Velocity)
include h

theorem reg_charge (e : 0 < ε) (a : ε ≤ 1) :
    convolve (charge γ ε) P.val v ≤ chargeBudget M L * br (max γ 0) v := by
  let p := max γ 0
  have b : 0 ≤ p := le_max_right _ _
  have u : p ≤ 6 := max_le (by linarith [h.hi]) (by norm_num)
  have d (z) := (charge_bounds z h.lo h.hi e).1
  have m := zero_le_one.trans h.one
  have q := charge_chi h.lo h.hi e a
  have t : ∀ w, charge γ ε (v-w) ≤
      32 * (charge γ ε (v-w) * chi (v-w)) + (64 * br p v) * br 6 w := by
    intro w
    have s := br_pos p v
    have g := br_pos 6 w
    have z := d (v-w)
    rcases lt_or_ge ‖v-w‖ 1 with k|k
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left (chi_lower k) z]
    · refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
        (mul_nonneg z (chi_pos _).le)) ((charge_far h.lo h.hi e a k).trans ?_)
      exact (mul_le_mul_of_nonneg_left (br_sub_six b u v w) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
        (by ring)
  have i := PDF.integrable_of_cap h.cap (q.1.comp_sub_left v)
  have j := h.lower_int (momentOrder_ge γ)
  rw [← Mild.inner]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => d _)
    ((i.const_mul 32).add (j.const_mul (64 * br p v))) (ae_of_all _ t)).trans ?_
  rw [integral_add' (i.const_mul 32) (j.const_mul _),integral_const_mul,integral_const_mul]
  have k := (PDF.local_le h.cap q.1 (fun z => mul_nonneg (d _) (chi_pos z).le) v).trans
    (mul_le_mul_of_nonneg_left q.2 m)
  have c := h.lower_le (momentOrder_ge γ)
  have f := br_pos p v
  calc
    _ ≤ 32 * (M * chargeConst) + 64 * br p v * L := add_le_add
      (mul_le_mul_of_nonneg_left k (by norm_num)) (mul_le_mul_of_nonneg_left c (by positivity))
    _ ≤ _ := by
      unfold chargeBudget
      have y := chargeConst_nn
      change _ ≤ _ * br p v
      linarith only [le_mul_of_one_le_right (show 0 ≤ M*chargeConst by positivity) (br_ge b v)]

theorem c_bound (d : Profile P.val) :
    |cBar γ P.val v| ≤ chargeBudget M L * br (max γ 0) v := by
  have b := lim_charge (show Spatial γ P.val from ⟨d,h.lo,h.hi⟩) v
  have n : 0 ≤ -cBar γ P.val v := by
    refine ge_of_tendsto b ?_
    filter_upwards [self_mem_nhdsWithin] with ε e
    exact integral_nonneg fun z => mul_nonneg (charge_bounds z h.lo h.hi e).1 (P.nonneg _)
  rw [abs_of_nonpos (neg_nonneg.mp n)]
  refine le_of_tendsto b ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε e
  exact h.reg_charge v e.1 e.2

end Slice

end KacLandau
end
