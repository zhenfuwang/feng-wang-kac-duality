import KacLandau.JointFisherRepresentation

/-! # Distributional interpretation in every particle coordinate -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open MaxwellMolecules
open scoped RealInnerProductSpace

theorem inner_identity (P : PDF (Config n)) (w : Scores P) (v : Field n) :
    ⟪w,v.image P⟫ = ∫ x, ∑ i, w x i * coord i (v.val x) ∂P.prob := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [v.image_ae P] with x d
  rw [d,Function.comp_apply,PiLp.inner_apply]
  simp [mul_comm]

def probe (i : Index n) (φ : Config n → ℝ)
    (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) : Field n :=
  ⟨fun x => φ x • unit i,d.smul contDiff_const,k.smul_right⟩

theorem coord_unit (i j : Index n) : coord i (unit j) = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst j; simp [unit,basis_apply]
  simp only [e,↓reduceIte]
  by_cases h : i.1 = j.1
  · have b : i.2 ≠ j.2 := fun w => e (Prod.ext h w)
    simp [unit,basis_apply,h,b]
  simp [unit,h]

theorem div_probe (i : Index n) (φ : Config n → ℝ) (d : ContDiff ℝ 1 φ)
    (k : HasCompactSupport φ) (x : Config n) :
    div (probe i φ d k) x = fderiv ℝ φ x (unit i) := by
  rw [div_sum,Finset.sum_eq_single i]
  · simp [probe,Function.comp_def,unit,basis_apply]
  · intro j _ h
    have b : coord j ∘ (probe i φ d k).val = fun _ => 0 := by
      funext y
      simp only [Function.comp_apply,probe,map_smul,coord_unit,h,↓reduceIte,smul_zero]
    simp [b]
  simp

theorem WeakScore.distribution {w : Scores P} (h : WeakScore P w)
    (i : Index n) {φ : Config n → ℝ} (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (unit i) ∂P.prob) = -∫ x, w x i * φ x ∂P.prob := by
  have b := h (probe i φ d k)
  rw [inner_identity,Field.average] at b
  simp_rw [div_probe] at b
  simp only [probe,map_smul,coord_unit,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at b
  rw [b,neg_neg]

end JointFisher

end KacLandau
end
