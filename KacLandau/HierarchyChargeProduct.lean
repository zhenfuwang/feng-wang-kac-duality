import KacLandau.HierarchyChargeLimit

/-! # Moving one charge through a product integral -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u w : X × Velocity → ℝ} {B : ℝ}

def onSlot (γ ε : ℝ) (P : PDF Velocity) (u : X × Velocity → ℝ) (z : X × Velocity) :=
  applyCharge γ ε P (fun y => u (z.1,y)) z.2

theorem slot_meas (γ ε : ℝ) (P : PDF Velocity) (m : Measurable u) :
    Measurable (onSlot γ ε P u) := by
  have d : Measurable (fun z : (X × Velocity) × Velocity =>
      charge γ ε (z.1.2-z.2) * u (z.1.1,z.2)) := by
    have c := charge_meas γ ε
    fun_prop
  exact d.stronglyMeasurable.integral_prod_right'.measurable

theorem slot_schur (s : Slice γ M L P) (e : ε ∈ Ioc 0 1)
    (m : Measurable u) (i : MemLp u 2 (μ.prod P.prob)) :
    MemLp (onSlot γ ε P u) 2 (μ.prod P.prob) ∧
    (∫ z, onSlot γ ε P u z ^ 2 ∂μ.prod P.prob) ≤
      price M L ^ 2 * ∫ z, u z ^ 2 ∂μ.prod P.prob := by
  have a := slot_meas γ ε P m
  have k := i.integrable_sq
  have d := prod_bound (μ := μ) (ν := P.prob)
    ((a.pow_const 2).aestronglyMeasurable) (fun _ => sq_nonneg _)
    (k.integral_prod_left.const_mul (price M L ^ 2))
  have l := d (k.prod_right_ae.mono fun x b =>
    charge_schur s e (u := fun y => u (x,y)) (m.comp measurable_prodMk_left)
      ((memLp_two_iff_integrable_sq (m.comp measurable_prodMk_left).aestronglyMeasurable).mpr b))
  rw [integral_const_mul,← integral_prod _ k] at l
  exact ⟨(memLp_two_iff_integrable_sq a.aestronglyMeasurable).mpr l.1,l.2⟩

theorem flip (s : Slice γ M L P) (e : ε ∈ Ioc 0 1)
    {g h : Velocity → ℝ} (m : Measurable g) (i : MemLp g 2 P.prob)
    (n : Measurable h) (j : MemLp h 2 P.prob) :
    (∫ x, applyCharge γ ε P g x * h x ∂P.prob) =
      ∫ y, g y * applyCharge γ ε P h y ∂P.prob := by
  let F (z : Velocity × Velocity) := charge γ ε (z.1-z.2) * g z.2 * h z.1
  have a := (work_int s e m i).1.swap
  have b := (work_int s e n j).1
  have k : Measurable F := by
    have d := charge_meas γ ε
    unfold F
    fun_prop
  have t := (cs a b (fun z => work_nn s e g z.2 z.1)
    (fun z => work_nn s e h z.1 z.2) k.aestronglyMeasurable (fun z => by
      simp only [F,Function.comp_apply,Prod.swap,work,row,charge_swap γ ε z.2 z.1]
      have px := size_pos z.1
      have py := size_pos z.2
      exact le_of_eq (by field_simp))).1
  rw [← show (∫ z, F z ∂P.prob.prod P.prob) =
      ∫ x, applyCharge γ ε P g x * h x ∂P.prob by
    rw [integral_prod _ t]
    simp only [F,applyCharge,integral_mul_const]]
  rw [integral_prod_symm _ t]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [applyCharge]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [F,charge_swap γ ε x y]
    ring)

theorem slot_flip (s : Slice γ M L P) (e : ε ∈ Ioc 0 1)
    (m : Measurable u) (i : MemLp u 2 (μ.prod P.prob))
    (n : Measurable w) (j : MemLp w 2 (μ.prod P.prob)) :
    (∫ z, onSlot γ ε P u z * w z ∂μ.prod P.prob) =
      ∫ z, u z * onSlot γ ε P w z ∂μ.prod P.prob := by
  rw [integral_prod (fun z => onSlot γ ε P u z * w z) ((slot_schur s e m i).1.integrable_mul j),
    integral_prod (fun z => u z * onSlot γ ε P w z) (i.integrable_mul (slot_schur s e n j).1)]
  apply integral_congr_ae
  filter_upwards [i.integrable_sq.prod_right_ae,j.integrable_sq.prod_right_ae] with x r t
  have c := m.comp (measurable_prodMk_left (x := x))
  have d := n.comp (measurable_prodMk_left (x := x))
  exact flip s e c ((memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr r) d
    ((memLp_two_iff_integrable_sq d.aestronglyMeasurable).mpr t)

end KacLandau.Hierarchy.Exchange
end
