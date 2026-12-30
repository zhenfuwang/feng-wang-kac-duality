import KacLandau.JointFisherSlice

/-! # Distributional derivatives of a product law -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace InitialScore
open MaxwellMolecules JointFisher
variable {γ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}
    (h : InitialScore γ R p)

include h in
theorem joint_partial (i : Index n)
    {φ : Config n → ℝ} (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    Integrable (fun x => fderiv ℝ φ x (unit i)) (law n R.prob) ∧
    Integrable (fun x : Config n => p (x i.1) i.2 * φ x) (law n R.prob) ∧
    (∫ x, fderiv ℝ φ x (unit i) ∂law n R.prob) =
      -∫ x : Config n, p (x i.1) i.2 * φ x ∂law n R.prob := by
  have j : Integrable (fun x => fderiv ℝ φ x (unit i)) (law n R.prob) :=
    ((d.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((k.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A (unit i)) rfl)
  obtain ⟨C,c⟩ := d.continuous.bounded_above_of_compact_support k
  have g : Integrable (fun v => p v i.2) R.prob := R.expect_int.mpr (h.int_partial _)
  have l : Integrable (fun x : Config n => p (x i.1) i.2 * φ x) (law n R.prob) :=
    ((mp_eval R.prob i.1).integrable_comp_of_integrable g).mul_bdd
      d.continuous.aestronglyMeasurable (ae_of_all _ c)
  refine ⟨j,l,?_⟩
  cases n with
  | zero => exact Fin.elim0 i.1
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i.1).symm
    have m : MeasurePreserving e (R.prob.prod (law n R.prob)) (law (n+1) R.prob) :=
      (measurePreserving_piFinSuccAbove (α := fun _ => Velocity) (fun _ => R.prob) i.1).symm
    erw [← mp_int m j,← mp_int m l,integral_prod_symm _ (m.integrable_comp_of_integrable j),
      integral_prod_symm _ (m.integrable_comp_of_integrable l),← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => h.slice i.1 i.2 x d k)

end InitialScore

end KacLandau
end
