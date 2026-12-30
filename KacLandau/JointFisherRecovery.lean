import KacLandau.JointFisherParts

/-! # Recovery fields from smooth densities, including their zero sets -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open MaxwellMolecules

/-- Classical Fisher density with respect to Lebesgue measure. -/
def density (P : PDF (Config n)) (x : Config n) :=
  ∑ i, derivative P i x ^ 2 / P x

theorem density_nn (P : PDF (Config n)) (x : Config n) : 0 ≤ density P x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (P.nonneg x)

theorem payoff_expand (P : PDF (Config n)) (v : Field n) (x : Config n) :
    payoff P v x = ∑ i, (-2 * (derivative P i x * coord i (v.val x)) -
      P x * coord i (v.val x)^2) := by
  rw [payoff,coupling,energy_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_sub_distrib]

theorem payoff_le (P : PDF (Config n)) (v : Field n) (x : Config n) :
    payoff P v x ≤ density P x := by
  rw [payoff_expand]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (P.nonneg x).eq_or_lt with e|e
  · simp [partial_zero P e.symm,e.symm]
  rw [le_div_iff₀ e]
  nlinarith [sq_nonneg (derivative P i x + P x * coord i (v.val x))]

def gradient (P : PDF (Config n)) (x : Config n) :=
  ∑ i : Index n, derivative P i x • unit i

theorem gradient_coord (P : PDF (Config n)) (i : Index n) (x : Config n) :
    coord i (gradient P x) = derivative P i x := by
  rw [gradient,map_sum,Finset.sum_eq_single i]
  · simp [unit,basis_apply]
  · intro j _ h
    by_cases e : i.1 = j.1
    · have d : i.2 ≠ j.2 := fun w => h (Prod.ext e w).symm
      simp [unit,basis_apply,e,d]
    simp [unit,e]
  simp

def recover (h : ContDiff ℝ 2 P.val) (k : ℕ) : Field n where
  val x := shellCut k x • ((-1 / (P x + radius k)) • gradient P x)
  smooth := by
    have b : ContDiff ℝ 1 (gradient P) :=
      ContDiff.sum fun i _ => (partial_smooth h i).smul contDiff_const
    have e : ContDiff ℝ 1 (fun x => -1 / (P x + radius k)) :=
      contDiff_const.div ((h.of_le (by decide)).add contDiff_const) fun x =>
        (add_pos_of_nonneg_of_pos (P.nonneg x) (radius_pos k)).ne'
    exact ((shellCut_smooth k).of_le (by decide)).smul (e.smul b)
  support := (shellCut_support k).smul_right

def fraction (P : PDF (Config n)) (k : ℕ) (x : Config n) :=
  shellCut k x * (P x / (P x + radius k))

theorem fraction_bounds (P : PDF (Config n)) (k : ℕ) (x : Config n) :
    fraction P k x ∈ Icc (0:ℝ) 1 := by
  have b := add_pos_of_nonneg_of_pos (P.nonneg x) (radius_pos k)
  exact ⟨mul_nonneg (shellCut_nn k x) (div_nonneg (P.nonneg x) b.le),
    (mul_le_of_le_one_right (shellCut_nn k x)
      ((div_le_one b).mpr (le_add_of_nonneg_right (radius_pos k).le))).trans (shellCut_le _ _)⟩

theorem recover_eq (h : ContDiff ℝ 2 P.val) (k : ℕ) (x : Config n) :
    payoff P (recover h k) x =
      (2 * fraction P k x - fraction P k x ^ 2) * density P x := by
  rw [payoff_expand,density,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [recover,map_smul,smul_eq_mul,gradient_coord,fraction]
  rcases (P.nonneg x).eq_or_lt with e|e
  · simp [partial_zero P e.symm,e.symm]
  have p := radius_pos k
  field_simp

end JointFisher

end KacLandau
end
