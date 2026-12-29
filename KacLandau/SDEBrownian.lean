import KacLandau.SDEEdges
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Independent Brownian drivers and the antisymmetric array

Starting from a scalar Brownian motion, use the finite product probability
space with one factor for every edge and Cartesian coordinate. Independence
is proved for arbitrary finite observation grids, which may differ between
coordinates. The continuity statements concern whole paths.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace KacLandau.SDE

abbrev Channel (n : ℕ) := ↥(edges n) × Axis

abbrev Samples (n : ℕ) (Ω : Type*) := Channel n → Ω

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {n : ℕ}

def productLaw (n : ℕ) (P : Measure Ω) : Measure (Samples n Ω) :=
  Measure.pi (fun _ => P)

instance : IsProbabilityMeasure (productLaw n P) := by unfold productLaw; infer_instance

def driver (B : ℝ≥0 → Ω → ℝ) (c : Channel n) (t : ℝ≥0) (ω : Samples n Ω) :=
  B t (ω c)

theorem driver_brownian (h : IsBrownianReal B P) (c : Channel n) :
    IsBrownianReal (driver B c) (productLaw n P) := by
  have m := measurePreserving_eval (fun _ : Channel n => P) c
  refine ⟨⟨fun I => (h.hasLaw I).comp m.hasLaw⟩,?_⟩
  exact m.quasiMeasurePreserving.tendsto_ae.eventually h.cont

theorem independent_grids (h : IsBrownianReal B P) (I : Channel n → Finset ℝ≥0) :
    iIndepFun (fun c (ω : Samples n Ω) => (I c).restrict (fun t => driver B c t ω))
      (productLaw n P) := by
  exact iIndepFun_pi (μ := fun _ : Channel n => P)
    (X := fun c ω => (I c).restrict (fun t => B t ω)) fun c => (h.hasLaw (I c)).aemeasurable

theorem independent_paths (m : ∀ t, Measurable (B t)) (n : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    iIndepFun (fun c (ω : Samples n Ω) t => driver B c t ω) (productLaw n P) :=
  iIndepFun_pi (μ := fun _ : Channel n => P)
    (X := fun _ ω t => B t ω) fun _ => ((show Measurable (fun ω t => B t ω) from Measurable.of_eval m)).aemeasurable

def upper (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Samples n Ω) : Increments n :=
  fun i j a => if h : (i,j) ∈ edges n then driver B (⟨(i,j),h⟩,a) t ω else 0

def Z (B : ℝ≥0 → Ω → ℝ) (i j : Fin n) (a : Axis) (t : ℝ≥0) (ω : Samples n Ω) :=
  oriented (upper B t ω) i j a

omit [MeasurableSpace Ω] in
theorem Z_skew (i j : Fin n) (a : Axis) (t : ℝ≥0) (ω : Samples n Ω) :
    Z B j i a t ω = -Z B i j a t ω := oriented_skew _ _ _ _

omit [MeasurableSpace Ω] in
@[simp] theorem Z_self (i : Fin n) (a : Axis) : Z B i i a = 0 := by
  funext t ω
  simp [Z,oriented]

omit [MeasurableSpace Ω] in
theorem Z_upper {i j : Fin n} (a : Axis) (l : i < j) :
    Z B i j a = driver B (⟨(i,j),(mem_edges _).mpr l⟩,a) := by
  funext t ω
  rw [Z,oriented,ite_eq_left l,upper,dite_eq_left ((mem_edges _).mpr l)]

theorem Z_brownian (h : IsBrownianReal B P) {i j : Fin n} (a : Axis) (d : i ≠ j) :
    IsBrownianReal (Z B i j a) (productLaw n P) := by
  rcases lt_or_gt_of_ne d with l|l
  · rw [Z_upper a l]
    exact driver_brownian h _
  · rw [show Z B i j a = -Z B j i a from funext fun t => funext fun ω => Z_skew j i a t ω,
      Z_upper a l]
    exact (driver_brownian h _).neg

end KacLandau.SDE
end
