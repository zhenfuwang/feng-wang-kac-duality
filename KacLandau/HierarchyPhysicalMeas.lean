import KacLandau.HierarchyPhysicalForce

/-! # Measurability of the ordered parts of the source -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


open Rows
theorem joint_ratio_first (h : Regular f a) (γ : ℝ) :
    Joint (fun t => directedRatio γ (f t)) := by
  have b := joint_of_cont (H := fun t => directedHessian γ (f t)) (by
    intro t ht z
    have e (i j) := (h.time_hess i j).time t ht z.1
    unfold directedHessian contract
    fun_prop) (by
      intro t ht
      have e (i j) := ((h.profile ht).hess i j).cont.measurable
      unfold directedHessian contract
      fun_prop)
  have v := joint_pdf h
  unfold Joint at *
  exact b.div (v.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem contract_joint (h : Regular f a) {V : ℝ → Velocity × Velocity → ℝ} (d : Joint V)
    {H : ℝ → (Velocity × Velocity) × Config n → ℝ} (j : Rows.Joint H) :
    Measurable (fun t : Ioi (0:ℝ) =>
      ∫ z, V t z *
        (∫ x, H t (z,x) ∂law n (f t).prob) ∂(f t).prob.prod (f t).prob) := by
  have b := Rows.joint_tensor h n
  have p := Rows.joint_pdf h
  unfold Rows.Joint at *
  let G (r : (ℝ × (Velocity × Velocity)) × Config n) :=
    (f (posTime r.1.1)).tensor n r.2 * H (posTime r.1.1) (r.1.2,r.2)
  have w : Measurable G :=
    (b.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (j.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have y := w.stronglyMeasurable.integral_prod_right' (ν := volume)
  have q := ((p.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (p.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul (d.mul y.measurable)
  have l := (q.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert l.comp (show Measurable (fun t : Ioi (0:ℝ) => t.val) from measurable_subtype_coe) using 1
  funext t
  simp only [Function.comp_apply,Pi.mul_apply,G,posTime_eq t.property,PDF.expect_pair,← PDF.prob_tensor,
    PDF.expect]

private theorem insert_meas (n : ℕ) :
    Measurable (fun z : Velocity × Config n => prependVelocity z.1 z.2) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) 0).symm.measurable


theorem same_joint (h : Regular f a) {V : ℝ → Velocity × Velocity → ℝ} (j : Joint V)
    {u w : ℝ → Config (n+1) → ℝ} (c : Joint u) (d : Joint w) :
    Measurable (fun t : Ioi (0:ℝ) => samePair (f t.val).prob (V t.val) (u t.val) (w t.val)) := by
  simp only [samePair]
  refine contract_joint h j
    (H := fun t z => u t (prependVelocity z.1.1 z.2) * w t (prependVelocity z.1.2 z.2)) ?_
  unfold Rows.Joint at *
  exact (c.comp (measurable_fst.prodMk ((insert_meas n).comp
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))))).mul
    (d.comp (measurable_fst.prodMk ((insert_meas n).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))))


theorem joint_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {g : ℝ → X → ℝ} (m : Joint g) {φ : Y → X} (j : Measurable φ) :
    Joint (fun t => g t ∘ φ) :=
  m.comp (measurable_fst.prodMk (j.comp measurable_snd))

end Physical

end KacLandau.Hierarchy.Exchange
end
