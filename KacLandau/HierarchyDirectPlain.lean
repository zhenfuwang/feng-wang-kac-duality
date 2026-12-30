import KacLandau.HierarchyDirectUnique
import KacLandau.Duality

/-! # Integrating the finite hierarchy without a time weight -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {W : ∀ N, ℝ → Test (Config N)}

variable {u v' : ℝ → ℝ} {b c : ℝ}

structure Plain (s T : ℝ) (u : ℝ → ℝ) (b : ℝ) : Prop where
  time : IntervalIntegrable u volume s T
  eval : (∫ t in s..T, u t) = b

theorem Plain.add (h : Plain s T u b) (j : Plain s T v' c) :
    Plain s T (fun t => u t + v' t) (b+c) := by
  refine ⟨h.time.add j.time,?_⟩
  simp only [intervalIntegral.integral_add h.time j.time,h.eval,j.eval]

theorem Plain.half (h : Plain s T u b) :
    Plain s T (fun t => u t / 2) (b/2) := by
  refine ⟨h.time.div_const _,?_⟩
  simp only [intervalIntegral.integral_div,h.eval]

theorem Plain.sum {ι : Type*} (I : Finset ι) {U : ℝ → ι → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ I, Plain s T (fun t => U t i) (B i)) :
    Plain s T (fun t => ∑ i ∈ I, U t i) (∑ i ∈ I, B i) := by
  refine ⟨?_,?_⟩
  · have e : (fun t => ∑ i ∈ I, U t i) = ∑ i ∈ I, fun t => U t i := by
      funext t
      simp only [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum I (fun i hi => (h i hi).time)
  rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).time)]
  exact sum_congr rfl fun i hi => (h i hi).eval

open Rows in
theorem plain_rows (p q : Fin R) (S : Labels R) {M : ℝ → Data R} {D : Data R}
    (e : ∀ k u, Plain s T (fun t => M t k u) (D k u)) (i : Term) :
    Plain s T (fun t => termsOf p q S (M t) i) (termsOf p q S D i) := by
  cases i <;> simp only [termsOf,Rows.inner,Rows.outer,Rows.keep,Rows.drop,Rows.shift,
    Rows.one,Rows.two,down]
  all_goals
    repeat' first
      | exact e _ _
      | apply Plain.half
      | apply Plain.add
      | apply Plain.sum; intro _ _



theorem whole (h : Regular f a) {J : Weights R} (r : ∀ k, PairTest f T (J k))
    (z : 0 < T) (b : Bridge.bounded f T v) (sv : Slices T v) (p q : Fin R)
    (S : Labels R) (i : Term) :
    Plain 0 T (fun t => contractions f J p q S v t i) (termsOf p q S (spatialTable f T J v) i) := by
  obtain ⟨G,g,e⟩ := projected_slices h r
  have x := e v sv
  have entry (k u) : IntegrableOn (fun t => onSlice f J v t k u) (Icc 0 T) :=
    (Bridge.entry_int b g k u).congr (x.mono fun t ht => congrFun (congrFun ht k) u)
  refine plain_rows p q S (M := onSlice f J v) (D := spatialTable f T J v) (fun k u =>
    ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le z.le).mpr (entry k u),?_⟩) i
  rw [intervalIntegral.integral_of_le z.le,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rfl

end KacLandau.Hierarchy.Exchange.Identify
end
