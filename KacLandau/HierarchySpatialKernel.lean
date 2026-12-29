import KacLandau.HierarchySpatialSample

/-! # Fixed-time integrability and cancellations for hidden coordinates -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

theorem single_mp (h : G p = P) :
    MeasurePreserving (fun x : Config R => x p) (product G).prob P.prob := by
  rw [product_law,← h]
  exact measurePreserving_eval (fun i => (G i).prob) p

theorem double_mp (hp : G p = P) (hq : G q = P) (d : p ≠ q) :
    MeasurePreserving (fun x : Config R => (x p,x q)) (product G).prob (P.prob.prod P.prob) := by
  have h (r : Fin 2) : G (KacLandau.two p q r) = (fun _ => P) r := by
    unfold KacLandau.two
    split <;> assumption
  have b := mp_select (two_inj d) h
  rw [product_law (fun _ : Fin 2 => P)] at b
  exact (measurePreserving_finTwoArrow P.prob).comp b

variable (h : Reference γ f a) (ht : 0 < t)
include h ht

theorem score_int : Integrable (score (f t) (a t)) (f t).prob := by
  rw [PDF.expect_int]
  exact (h.dt.at_time ht).integrable.congr (ae_of_all _ fun _ => (h.supp ht _).symm)

theorem ratio_int (lo : -3 ≤ γ) (up : γ ≤ 1) :
    Integrable (ratio γ (f t)) ((f t).prob.prod (f t).prob) := by
  let G : Factors 2 := fun _ => f t
  have d : (0 : Fin 2) ≠ 1 := by decide
  have mp := double_mp (G := G) rfl rfl d
  have m : Measurable (ratio γ (f t)) :=
    ((h.profile ht).raw_meas γ).div (((f t).meas.comp measurable_fst).mul
      ((f t).meas.comp measurable_snd))
  rw [← mp.map_eq,integrable_map_measure m.aestronglyMeasurable mp.measurable.aemeasurable,
    PDF.expect_int]
  let H := mix G ∅ (f t)
  have g (i) : Profile (H i).val := by simpa [H,mix] using (h.profile ht)
  have e := (product_domain H g lo up).edge_integrable (product_smooth H g) 0 1
  have l := hidden_edge (g := G) (s := ∅) h ht (fun _ => h.profile ht)
    (by simp : (0 : Fin 2) ∈ (∅ : Labels 2)ᶜ) (by simp) d
  have k : H = G := by funext i; simp [H,mix,G]
  change ∀ᵐ x : Config 2, edgeAction γ (product H).val 0 1 x =
    product H x * ratio γ (f t) (x 0,x 1) at l
  rw [k] at l e
  exact e.congr l

theorem ordered_int : Integrable (directedRatio γ (f t)) ((f t).prob.prod (f t).prob) := by
  let D (i j : Axis) (z : Velocity × Velocity) :=
    hess (f t).val z.1 i j * (diffusion γ (z.1-z.2) i j * f t z.2)
  have v (i j) : Integrable (D i j) :=
    ((h.spatial ht).ma i j).product_int ((h.spatial ht).hess i j) (h.spatial ht).rap
  have b := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => v i j
  rw [PDF.expect_pair_int]
  refine b.congr ?_
  filter_upwards [h.raw_zero ht] with z hz
  change (∑ i, ∑ j, D i j z) = _
  have e : (∑ i, ∑ j, D i j z) = directedHessian γ (f t) z * f t z.2 := by
    simp only [directedHessian,contract,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold D; ring
  rw [e,directedRatio]
  by_cases y : f t z.1 = 0
  · by_cases k : f t z.2 = 0
    · simp [k,y]
    have : directedHessian γ (f t) z = 0 := directedHessian_zero k y (hz y)
    simp [this]
  field_simp

theorem kernel_int (lo : -3 ≤ γ) (up : γ ≤ 1) :
    Integrable (directedKernel γ (f t) (a t)) ((f t).prob.prod (f t).prob) := by
  have b := ordered_int h ht
  exact (measurePreserving_fst.integrable_comp_of_integrable (score_int h ht)).sub
    ((((ratio_int h ht lo up).add b).sub
      (Measure.measurePreserving_swap.integrable_comp_of_integrable b)).div_const 2)

end KacLandau.Hierarchy.SpatialRows
end
