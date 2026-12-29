import KacLandau.HierarchyProfileLimit

/-! # The tested hierarchy for the signed dual realization

One family works simultaneously for all levels, label sets and tests.
The convergence is along the full sequence. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace KacLandau.Hierarchy
open Compactness Duality Rows Scaling

variable {T M γ A : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble} {k : ℕ} {φ : Velocity → ℝ}

theorem hierarchy_limits (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (z : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < A) (b : ∀ v, |φ v| ≤ A) :
    let C := traceProfile ((∫ v, φ v ∂(f T).prob)^k)
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      StrongProfile f T (physical k A W) ((∫ v, φ v ∂(f T).prob)^k) ∧
      TestsLimit f T (physical k A W) id C ∧
      ∀ (R : ℕ) (p q : Fin R) (s : Labels R), p ∉ s → q ∉ s → p ≠ q →
        (∀ G : Fields R, Rows.Admissible f T G → ∀ i : Term,
          Tendsto (fun N => rescale s.card N
            (termsOf p q s (table f T G (unscaled f (physical k A W) N))) i) atTop
              (𝓝 (termsOf p q s (table f T G C) i))) ∧
        (∀ U : Weights R, (∀ j, Joint (U j)) →
          ∀ B : ℝ, (∀ j t, 0 < t → ∀ x, |U j t x| ≤ B) → ∀ i : Term,
          let J : Weights R := fun j t x => U j t x * weightField γ f a p q j t x
          Tendsto (fun N => rescale s.card N
            (termsOf p q s (spatialTable f T J (unscaled f (physical k A W) N))) i) atTop
              (𝓝 (termsOf p q s (spatialTable f T J C) i))) := by
  intro C
  obtain ⟨W,y,wm,r⟩ := realized_profile h sys info moment z hk d bp b
  have g := (h.reference moment).toRegular
  have l := r.tests g (fun n N => physical_cap T f k bp y n N
    (Version.lift_scaled g k A n N (W := W) (wm N))) strictMono_id
  refine ⟨W,y,r,l,fun R p q s hp hq e => ⟨fun _ adm i => term_limit hp hq e l adm i,?_⟩⟩
  have v₂ : Rows.Spatial f T C := fun n => ae_of_all _ (fun _ => memLp_const _)
  have m : ∀ N, Rows.Spatial f T (unscaled f (physical k A W) N) := by
    intro N
    refine unscaled_spatial (B := A^k) f T (ae_of_all _ fun t =>
      ⟨(measurable_const.mul (W N t).meas).sub measurable_const,physical_bound k bp _,?_⟩)
    intro ρ x
    unfold physical signed
    rw [(y N).1]
  exact fun _ me _ bd i => singular_terms h info moment z hp hq e l v₂ m me bd i

end KacLandau.Hierarchy
end
