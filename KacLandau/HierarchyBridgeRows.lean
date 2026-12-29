import KacLandau.HierarchyBridge

/-!
# Commutation of the fourteen rows with the endpoint time test

Every sum, including the two ordered deletions with the factor 1/2,
commutes with the scalar time integral. This transfers identities of the
spatial rows at a single time to identities of the integrated table.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Scaling

variable {s T : ℝ} {R : ℕ} {u v : ℝ → ℝ} {b c : ℝ}

structure Computes (s T : ℝ) (u : ℝ → ℝ) (b : ℝ) : Prop where
  time : IntervalIntegrable u volume s T
  eval : (∫ t in s..T, (t-s) * u t) = b

theorem Computes.weight (h : Computes s T u b) :
    IntervalIntegrable (fun t => (t-s)*u t) volume s T :=
  h.time.continuousOn_mul (continuous_id.sub continuous_const).continuousOn

theorem Computes.add (h : Computes s T u b) (j : Computes s T v c) :
    Computes s T (fun t => u t + v t) (b+c) := by
  refine ⟨h.time.add j.time,?_⟩
  simp only [mul_add,intervalIntegral.integral_add h.weight j.weight,h.eval,j.eval]

theorem Computes.times (A : ℝ) (h : Computes s T u b) :
    Computes s T (fun t => A*u t) (A*b) := by
  refine ⟨h.time.const_mul _,?_⟩
  simp only [mul_left_comm (_-s) A,intervalIntegral.integral_const_mul,h.eval]

theorem Computes.half (h : Computes s T u b) :
    Computes s T (fun t => u t / 2) (b/2) := by
  refine ⟨h.time.div_const _,?_⟩
  simp only [← mul_div_assoc,intervalIntegral.integral_div,h.eval]

theorem Computes.sum {ι : Type*} (I : Finset ι) {U : ℝ → ι → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ I, Computes s T (fun t => U t i) (B i)) :
    Computes s T (fun t => ∑ i ∈ I, U t i) (∑ i ∈ I, B i) := by
  refine ⟨?_,?_⟩
  · have e : (fun t => ∑ i ∈ I, U t i) = ∑ i ∈ I, fun t => U t i := by
      funext t
      simp only [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum I (fun i hi => (h i hi).time)
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).weight)]
  exact sum_congr rfl fun i hi => (h i hi).eval

open Rows in
theorem rows (p q : Fin R) (S : Labels R) {M : ℝ → Data R} {D : Data R}
    (e : ∀ k u, Computes s T (fun t => M t k u) (D k u)) (i : Term) :
    Computes s T (fun t => termsOf p q S (M t) i) (termsOf p q S D i) := by
  cases i <;> simp only [termsOf,Rows.inner,Rows.outer,Rows.keep,Rows.drop,Rows.shift,
    Rows.one,Rows.two,down]
  all_goals
    repeat' first
      | exact e _ _
      | apply Computes.half
      | apply Computes.add
      | apply Computes.sum; intro _ _

theorem Computes.sub (h : Computes s T u b) (j : Computes s T v c) :
    Computes s T (fun t => u t - v t) (b-c) := by
  refine ⟨h.time.sub j.time,?_⟩
  simp only [mul_sub,intervalIntegral.integral_sub h.weight j.weight,h.eval,j.eval]

theorem limiting_eval (n : ℕ) {U : ℝ → Term → ℝ} {B : Term → ℝ}
    (h : ∀ i, Computes s T (fun t => U t i) (B i)) :
    Computes s T (fun t => limiting n (U t)) (limiting n B) := by
  unfold limiting
  have e := Computes.times (-1) (h Term.outerExchange)
  simp only [neg_one_mul] at e
  exact ((e.sub (h _)).add (Computes.times _ (h _))).add (h _)

end KacLandau.Hierarchy.Bridge
end
