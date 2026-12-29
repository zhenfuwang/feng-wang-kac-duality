import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite families of independent particles

Projection onto an arbitrary list of distinct particle labels preserves the
product law. Disjoint lists give independent blocks. All expectations in the
proof are Bochner integrals, with integrability proved before using linearity.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace KacLandau

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
variable {μ : Measure X} {ν : Measure Y}

abbrev iid (ι : Type*) [Fintype ι] (μ : Measure X) : Measure (ι → X) :=
  Measure.pi (fun _ : ι => μ)

abbrev law (n : ℕ) (μ : Measure X) := iid (Fin n) μ

theorem int_mp {r : X → Y} (h : MeasurePreserving r μ ν)
    {g : Y → ℝ} (hg : Measurable g) :
    ∫ x, g (r x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]

theorem mp_int {r : X → Y} (h : MeasurePreserving r μ ν)
    {g : Y → ℝ} (hg : Integrable g ν) :
    ∫ x, g (r x) ∂μ = ∫ y, g y ∂ν := by
  have m : AEStronglyMeasurable g (μ.map r) := h.map_eq.symm ▸ hg.aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable m, h.map_eq]

/-- The range constraint used by the backward equation. -/
structure Test (X : Type*) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  bound : ∀ x, val x ∈ Set.Icc 0 1

instance : CoeFun (Test X) (fun _ => X → ℝ) := ⟨Test.val⟩

namespace Test

variable (w : Test X)

@[fun_prop] theorem measurable : Measurable fun x => w x := w.meas

theorem nonneg (x : X) : 0 ≤ w x := (w.bound x).1

theorem le_one (x : X) : w x ≤ 1 := (w.bound x).2

theorem norm_le (x : X) : ‖w x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (w.nonneg x)]
  exact w.le_one x

theorem integrable (μ : Measure X) [IsFiniteMeasure μ] : Integrable w.val μ :=
  (integrable_const (1:ℝ)).mono' w.meas.aestronglyMeasurable (ae_of_all μ w.norm_le)

theorem mul {f : X → ℝ} (h : Integrable f μ) : Integrable (fun x => f x * w x) μ := by
  simpa only [mul_comm] using h.bdd_mul w.meas.aestronglyMeasurable (ae_of_all μ w.norm_le)

def comp {r : Y → X} (hr : Measurable r) : Test Y :=
  ⟨w.val ∘ r, w.meas.comp hr, fun y => w.bound (r y)⟩

@[simp] theorem comp_apply {r : Y → X} (hr : Measurable r) (y : Y) : w.comp hr y = w (r y) := rfl

end Test

section Projection

variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem mp_eval (i : ι) : MeasurePreserving (fun x : ι → X => x i) (iid ι μ) μ :=
  measurePreserving_eval (fun _ : ι => μ) i

theorem mp_block {e : κ → ι} (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → X => x ∘ e) (iid ι μ) (iid κ μ) := by
  classical
  let p : ι → Prop := fun i => i ∈ Set.range e
  let : Fintype (Subtype p) := Subtype.fintype p
  let f : κ ≃ Subtype p := Equiv.ofInjective e he
  have a := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have b := (measurePreserving_piCongrLeft (fun _ : Subtype p => μ) f).symm
  exact b.comp (measurePreserving_fst.comp a)

theorem mp_blocks {e : κ → ι} {g : τ → ι} (he : Function.Injective e)
    (hg : Function.Injective g) (hd : ∀ i j, e i ≠ g j) :
    MeasurePreserving (fun x : ι → X => (x ∘ e, x ∘ g))
      (iid ι μ) ((iid κ μ).prod (iid τ μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ τ => μ)).comp
    (mp_block μ (he.sumElim hg hd))

def two (i j : ι) (k : Fin 2) := if k = 0 then i else j

omit [Fintype ι] in
theorem two_inj {i j : ι} (h : i ≠ j) : Function.Injective (two i j) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [two, h, h.symm]

theorem mp_pair {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x : ι → X => (x i, x j)) (iid ι μ) (μ.prod μ) :=
  (measurePreserving_finTwoArrow μ).comp (mp_block μ (two_inj h))

theorem mp_pairs {i j l r : ι} (h : i ≠ j) (g : l ≠ r)
    (il : i ≠ l) (ir : i ≠ r) (jl : j ≠ l) (jr : j ≠ r) :
    MeasurePreserving (fun x : ι → X => ((x i, x j), (x l, x r)))
      (iid ι μ) ((μ.prod μ).prod (μ.prod μ)) := by
  have d (a b : Fin 2) : two i j a ≠ two l r b := by
    unfold two
    split <;> split <;> assumption
  exact ((measurePreserving_finTwoArrow μ).prod (measurePreserving_finTwoArrow μ)).comp
    (mp_blocks μ (two_inj h) (two_inj g) d)

theorem mp_zip :
    MeasurePreserving (fun z : (ι → X) × (ι → X) => fun i => (z.1 i,z.2 i))
      ((iid ι μ).prod (iid ι μ)) (iid ι (μ.prod μ)) :=
  (measurePreserving_arrowProdEquivProdArrow X X ι (fun _ => μ) (fun _ => μ)).symm

theorem mp_fst :
    MeasurePreserving (fun z : ι → X × X => fun i => (z i).1)
      (iid ι (μ.prod μ)) (iid ι μ) :=
  measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) (fun _ => measurePreserving_fst)

end Projection

theorem independent_mul {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [SFinite ν] [SFinite ρ] {u : X → Y} {v : X → Z}
    (h : MeasurePreserving (fun x => (u x,v x)) μ (ν.prod ρ))
    {f : Y → ℝ} {g : Z → ℝ} (hf : Integrable f ν) (hg : Integrable g ρ) :
    ∫ x, f (u x) * g (v x) ∂μ = (∫ y, f y ∂ν) * ∫ z, g z ∂ρ :=
  (mp_int h (hf.mul_prod hg)).trans (integral_prod_mul f g)

end KacLandau
end
