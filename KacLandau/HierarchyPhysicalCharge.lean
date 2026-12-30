import KacLandau.HierarchyPhysicalMeas

/-! # Joint measurability of the regularized exchange integrals -/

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
theorem product_expect {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (P : PDF X) (Q : PDF Y) (g : X × Y → ℝ) :
    ∫ z, g z ∂P.prob.prod Q.prob = ∫ z, (P z.1 * Q z.2) * g z := by
  rw [PDF.prob,PDF.prob,prod_withDensity P.meas.ennreal_ofReal Q.meas.ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_mul (P.nonneg _)]
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun z : X × Y => P z.1 * Q z.2) by fun_prop).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (P.nonneg _) (Q.nonneg _)),smul_eq_mul]
  rfl

theorem split_joint (f : Curve) {u : ℝ → Config (n+1) → ℝ} (m : Joint u) :
    Joint (fun t => split (u t)) :=
  joint_comp m (φ := fun z : Config n × Velocity => prependVelocity z.2 z.1)
    (split_mp (f 0) n).measurable

theorem approx_joint (h : Regular f a) {u w : ℝ → Config (n+1) → ℝ}
    (m : Joint u) (j : Joint w) (γ ε : ℝ) :
    Measurable (fun t : ℝ => ∫ z,
      -onSlot γ ε (f (posTime t)) (split (u (posTime t))) z * split (w (posTime t)) z
      ∂(law n (f (posTime t)).prob).prod (f (posTime t)).prob) := by
  have p := joint_pdf h
  have q := joint_tensor h n
  have i := split_joint (f := f) m
  have k := split_joint (f := f) j
  unfold Joint at *
  let R (z : (ℝ × (Config n × Velocity)) × Velocity) :=
    f (posTime z.1.1) z.2 * (charge γ ε (z.1.2.2 - z.2) * split (u (posTime z.1.1)) (z.1.2.1,z.2))
  have l : Measurable R := by
    have c := charge_meas γ ε
    exact (p.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((c.comp (by fun_prop : Measurable (fun z : (ℝ × (Config n × Velocity)) × Velocity =>
        z.1.2.2 - z.2))).mul (i.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
  have r := l.stronglyMeasurable.integral_prod_right' (ν := volume)
  have e := ((q.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (p.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul (r.measurable.neg.mul k)
  simp only [← PDF.prob_tensor,product_expect,onSlot,applyCharge,PDF.expect]
  exact (e.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end Physical

end KacLandau.Hierarchy.Exchange
end
