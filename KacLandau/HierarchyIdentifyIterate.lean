import KacLandau.HierarchyIdentifyPair

/-! # The order of integration for the two mixed edges -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem left_iter {J : Sample n → ℝ} (a : Integrable J (measure P n)) :
    Integrable (fun z : Config n × Velocity => ∫ y, J ((z.2,y),z.1) ∂P.prob)
      ((law n P.prob).prod P.prob) ∧
    (∫ z, J z ∂measure P n) =
      ∫ z : Config n × Velocity, ∫ y, J ((z.2,y),z.1) ∂P.prob ∂(law n P.prob).prod P.prob := by
  have r := Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc (law n P.prob) P.prob P.prob)
  have h := r.integrable_comp_of_integrable a
  exact ⟨h.integral_prod_left,(mp_int r a).symm.trans (integral_prod _ h)⟩

theorem right_iter {J : Sample n → ℝ} (a : Integrable J (measure P n)) :
    (∫ z, J z ∂measure P n) =
      ∫ z : Velocity × Config n, ∫ y, J ((y,z.1),z.2) ∂P.prob ∂P.prob.prod (law n P.prob) := by
  have r := (measurePreserving_prodAssoc P.prob P.prob (law n P.prob)).symm
  have h := r.integrable_comp_of_integrable a
  exact (mp_int r a).symm.trans (integral_prod_symm _ h)

theorem sampling (P : PDF Velocity) (he : Function.Injective e) (hp : ∀ j, e j ≠ p)
    (i : Fin (n+1)) :
    MeasurePreserving (sample p e i) (law R P.prob) (measure P n) :=
  select_mp P (he.comp (Fin.succAbove_right_injective (p := i))) (fun _ => hp _)
    (fun j => he.ne (i.succAbove_ne j)) (hp i).symm

end KacLandau.Hierarchy.Exchange.Identify
end
