import KacLandau.JointFisherCoordinates

/-! # Integration by parts for joint Fisher tests -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open MaxwellMolecules

def coupling (P : PDF (Config n)) (v : Field n) (x : Config n) :=
  ∑ i, derivative P i x * coord i (v.val x)

def payoff (P : PDF (Config n)) (v : Field n) (x : Config n) :=
  -2 * coupling P v x - P x * energy (v.val x)

variable (h : ContDiff ℝ 1 P.val) (v : Field n)
include h

theorem by_parts (i : Index n) :
    let g := coord i ∘ v.val
    Integrable (fun x => P x * fderiv ℝ g x (unit i)) ∧
    Integrable (fun x => derivative P i x * g x) ∧
    (∫ x, P x * fderiv ℝ g x (unit i)) = -∫ x, derivative P i x * g x := by
  let g := coord i ∘ v.val
  have d : ContDiff ℝ 1 g := (coord i).contDiff.comp v.smooth
  have c : HasCompactSupport g := v.support.comp_left (map_zero _)
  have k : HasCompactSupport (fun x => fderiv ℝ g x (unit i)) :=
    (c.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A (unit i)) rfl
  have u : Integrable (fun x => P x * fderiv ℝ g x (unit i)) :=
    (h.continuous.mul ((d.continuous_fderiv (by decide)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport k.mul_left
  have w : Integrable (fun x => derivative P i x * g x) :=
    ((partial_cont h i).mul d.continuous).integrable_of_hasCompactSupport c.mul_left
  have a : Integrable (fun x => P x * g x) :=
    (h.continuous.mul d.continuous).integrable_of_hasCompactSupport c.mul_left
  exact ⟨u,w,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable w u a
    (fun x _ => h.differentiable (by decide) x) (fun x _ => d.differentiable (by decide) x)⟩

theorem divergence_identity :
    Integrable (fun x => P x * div v x) ∧ Integrable (coupling P v) ∧
      (∫ x, P x * div v x) = -∫ x, coupling P v x := by
  simp only [div_sum,Finset.mul_sum,coupling]
  have j (i : Index n) (_ : i ∈ Finset.univ) := (by_parts h v i).1
  have k (i : Index n) (_ : i ∈ Finset.univ) := (by_parts h v i).2.1
  refine ⟨integrable_finsetSum _ j,integrable_finsetSum _ k,?_⟩
  erw [integral_finsetSum _ j,integral_finsetSum _ k,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (by_parts h v i).2.2)

theorem payoff_int : Integrable (payoff P v) ∧
    (∫ x, integrand v x ∂P.prob) = ∫ x, payoff P v x := by
  have k : HasCompactSupport (energy ∘ v.val) := v.support.comp_left (by simp [energy,total,kinetic])
  have i : Integrable (fun x => P x * energy (v.val x)) :=
    (h.continuous.mul (energy_cont.comp v.smooth.continuous)).integrable_of_hasCompactSupport
      k.mul_left
  obtain ⟨j,b,y⟩ := divergence_identity h v
  refine ⟨(b.const_mul _).sub i,?_⟩
  rw [PDF.expect]
  simp only [payoff,integrand,mul_sub,show ∀ x, P x * (2 * div v x) = 2 * (P x * div v x)
    from fun x => mul_left_comm _ _ _]
  rw [integral_sub (j.const_mul _) i,integral_sub (b.const_mul _) i,integral_const_mul,
    integral_const_mul,y]
  ring

end JointFisher

end KacLandau
end
