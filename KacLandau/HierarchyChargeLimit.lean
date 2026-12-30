import KacLandau.HierarchyChargeSchur

/-! # The exchange charge including its singular part at γ = -3 -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

theorem charge_test {u : Velocity → ℝ} (p : Spatial γ (fun x => P x * u x)) (v : Velocity) :
    Tendsto (fun j => applyCharge γ (shrink j) P u v) atTop
      (𝓝 (-cBar γ (fun x => P x * u x) v)) := by
  have b : Tendsto shrink atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrink_lim,Eventually.of_forall shrink_pos⟩
  refine ((lim_charge p v).comp b).congr fun j => ?_
  simp only [applyCharge,Function.comp_apply,convolve_eq,PDF.expect]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- The distributional divergence acts boundedly on the weighted space.
No pointwise identification of div b off the origin is used. -/
theorem divergence_bound (s : Slice γ M L P) {u : Velocity → ℝ}
    (m : Measurable u) (i : MemLp u 2 P.prob)
    (p : Spatial γ (fun x => P x * u x)) :
    MemLp (cBar γ (fun x => P x * u x)) 2 P.prob ∧
    (∫ x, cBar γ (fun y => P y * u y) x ^ 2 ∂P.prob) ≤
      price M L ^ 2 * ∫ x, u x ^ 2 ∂P.prob := by
  have b (j) := charge_schur s (ε := shrink j) ⟨shrink_pos j,shrink_le j⟩ m i
  have q (x) : Tendsto (fun j => applyCharge γ (shrink j) P u x ^ 2) atTop
      (𝓝 (cBar γ (fun y => P y * u y) x ^ 2)) := by
    simpa only [neg_sq] using (charge_test p x).pow 2
  obtain ⟨a,d⟩ := integral_limit_bound (μ := P.prob)
    (u := fun j x => applyCharge γ (shrink j) P u x ^ 2) (ae_of_all _ q)
    (fun j => (b j).1) (fun _ => ae_of_all _ fun _ => sq_nonneg _) (fun j => (b j).2)
  exact ⟨(memLp_two_iff_integrable_sq p.gc.cont.aestronglyMeasurable).mpr a,d⟩

end KacLandau.Hierarchy.Exchange
end
