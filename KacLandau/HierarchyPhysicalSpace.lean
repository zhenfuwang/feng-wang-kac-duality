import KacLandau.HierarchyPhysicalForce
import KacLandau.EntropyWeakRiesz

/-! # A spatial Riesz representative for a weighted source -/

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


open scoped RealInnerProductSpace

theorem spatial_riesz (P : PDF Velocity) (F : (Config n → ℝ) → ℝ)
    (lin : ∀ {w y z : Config n → ℝ}, MemLp w 2 (law n P.prob) → MemLp y 2 (law n P.prob) →
      ∀ c : ℝ, (z =ᵐ[law n P.prob] fun x => c*w x + y x) → F z = c * F w + F y)
    (h : ∀ w, MemLp w 2 (law n P.prob) → |F w| ≤ A * √(normSq P.prob w)) :
    ∃ R : Bridge.Space n, ‖R‖^2 ≤ A^2 ∧ ∀ w : Config n → ℝ,
      Measurable w → MemLp w 2 (law n P.prob) →
      F w = ∫ x, R x * (√(P.tensor n x) * w x) := by
  let X := {w : Config n → ℝ // Measurable w ∧ MemLp w 2 (law n P.prob)}
  let J (w : X) (x : Config n) := √(P.tensor n x) * w.val x
  have i (w : X) : MemLp (J w) 2 volume :=
    lift_slice (fun _ => P) (fun _ => w.val) 0 w.property.1 w.property.2
  let L (w : X) := (i w).toLp (J w)
  let B (w : X) := F w.val
  let z : X := ⟨0,measurable_const,MemLp.zero⟩
  have iz : L z = 0 := by
    apply Lp.ext
    exact (i z).coeFn_toLp.trans (ae_of_all _ fun x => by simp [J,z])
  have bz : B z = 0 := by
    have d := h z.val z.property.2
    simpa [z,normSq,B] using d
  have add (w y : X) : ∃ r : X, L r = L w + L y ∧ B r = B w + B y := by
    let r : X := ⟨w.val + y.val,w.property.1.add y.property.1,w.property.2.add y.property.2⟩
    refine ⟨r,?_,?_⟩
    · apply Lp.ext
      refine (i r).coeFn_toLp.trans ((EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
      filter_upwards [(i w).coeFn_toLp,(i y).coeFn_toLp] with x a b
      simp only [Pi.add_apply,L,a,b,J,r,mul_add]
    exact (lin w.property.2 y.property.2 1
      (z := r.val) (ae_of_all _ fun x => by simp [r])).trans (by rw [one_mul])

  have scale (c : ℝ) (w : X) : ∃ r : X, L r = c • L w ∧ B r = c * B w := by
    let r : X := ⟨fun x => c * w.val x,measurable_const.mul w.property.1,w.property.2.const_mul c⟩
    refine ⟨r,?_,?_⟩
    · apply Lp.ext
      refine (i r).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
      filter_upwards [(i w).coeFn_toLp] with x a
      simp only [Pi.smul_apply,L,a,J,r,smul_eq_mul]
      ring
    exact (lin w.property.2 z.property.2 c
      (z := r.val) (ae_of_all _ fun x => by simp [r,z])).trans
      (by change c * B w + B z = _; rw [bz,add_zero])
  have bd (w : X) : 2 * B w - ‖L w‖ ^ 2 ≤ A^2 := by
    have a : ‖L w‖ ^ 2 = normSq P.prob w.val := by
      rw [← real_inner_self_eq_norm_sq,inner_weighted]
      simpa only [sq,J,lift,Compactness.mass,normSq] using
        lift_mass (fun _ => P) (fun _ => w.val) 0
    have b := h w.val w.property.2
    rw [← a,Real.sqrt_sq (norm_nonneg _)] at b
    unfold B
    nlinarith [(le_abs_self _).trans b,sq_nonneg (A-‖L w‖)]
  obtain ⟨R,b,r⟩ := Entropy.score_of_variational L B z iz bz add scale bd
  refine ⟨R,b,fun w m h => ?_⟩
  let y : X := ⟨w,m,h⟩
  refine (r y).symm.trans ?_
  rw [L2.inner_def]
  exact integral_congr_ae ((i y).coeFn_toLp.mono fun x hx => by
    simp only [L,hx,Real.inner_apply,J,y])

end Physical

end KacLandau.Hierarchy.Exchange
end
