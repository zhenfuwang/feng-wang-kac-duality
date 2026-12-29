import KacLandau.HierarchyKernel
import KacLandau.HierarchyScalingFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Corollary 4.3 against a time test

Work inside the positive time interval and keep derivatives on the
product tests. In the limit theorem the hypotheses concern convergence
of the fourteen tested contractions. No convergence of time derivatives
is assumed.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy
open Cluster Scaling

variable {N : ℕ} {a b γ T : ℝ} {η η' : ℝ → ℝ} {f : Curve} {d : ScalarField}

def testedCumulant (g : Factors N) (W : ℝ → Test (Config N)) (f : Curve)
    (s : Labels N) (t : ℝ) :=
  ∫ x, cumulant (f t).prob (W t).val s x ∂(product g).prob

def Contractions (γ : ℝ) (g : Factors N) (W : ℝ → Test (Config N))
    (f : Curve) (d : ScalarField) (s : Labels N) (t : ℝ) (u : Term → ℝ) :=
  let A := L γ g (f t) (W t)
  let B := D g (f t) (d t) (W t)
  Split (contrast (innerBlock A)) (contrast (mixedBlock A))
    (contrast (externalBlock A B)) (contrast (timeBlock B)) s u

structure TimeTest (η η' : ℝ → ℝ) (a b : ℝ) : Prop where
  left : η a = 0
  right : η b = 0
  derivative : ∀ t ∈ Icc a b, HasDerivAt η (η' t) t
  integrable : IntervalIntegrable η' volume a b

def timePair (a b : ℝ) (η y : ℝ → ℝ) := ∫ t in a..b, η t * y t

theorem weak_time (k : TimeTest η η' a b) (hab : a ≤ b)
    {y : ℝ → ℝ} {u : ℝ → Term → ℝ} {n : ℕ}
    (eq : ∀ t ∈ Icc a b, HasDerivAt y (tested n N (u t)) t)
    (j : ∀ i, IntervalIntegrable (fun t => u t i) volume a b) :
    -timePair a b η' y = tested n N (fun i => timePair a b η fun t => u t i) := by
  have e : ContinuousOn η (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (k.derivative t ht).continuousAt.continuousWithinAt
  have c : ContinuousOn y (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (eq t ht).continuousAt.continuousWithinAt
  have s : Ioo (min a b) (max a b) ⊆ Icc a b := by
    rw [min_eq_left hab,max_eq_right hab]
    exact Ioo_subset_Icc_self
  have r : IntervalIntegrable (fun t => tested n N (u t)) volume a b :=
    IntervalIntegrable.sum terms fun i _ => (j i).const_mul _
  have v := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt e c
    (fun t ht => k.derivative t (s ht)) (fun t ht => eq t (s ht)) k.integrable r
  rw [k.left,k.right,zero_mul,zero_mul,sub_zero,zero_sub] at v
  unfold timePair
  rw [← v]
  simp only [tested, mul_sum, mul_left_comm (η _) (coefficient _ _ _)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ((j i).continuousOn_mul e).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]


/-- Passing to the distributional equation at every fixed level. The
convergence assumptions are scalar, including the derivative on the
time test. The fourteen terms include the ones with vanishing coefficients. -/
theorem distributional_limit {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → ℕ}
    (growth : Tendsto K l atTop) (n : ℕ)
    (h : Regular f d) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (hab : a ≤ b) (inside : Icc a b ⊆ Ioo 0 T) (test : TimeTest η η' a b)
    (g : ∀ j, Factors (K j)) (p : ∀ j i, Profile (g j i).val)
    (W : ∀ j, ℝ → Test (Config (K j))) (w : ∀ j, Test (Config (K j)))
    (r : ∀ j, Represents γ T (w j) (W j))
    (s : ∀ j, Labels (K j)) (hs : ∀ᶠ j in l, (s j).card = n)
    (u : ι → ℝ → Term → ℝ)
    (split : ∀ᶠ j in l, ∀ t ∈ Icc a b, Contractions γ (g j) (W j) f d (s j) t (u j t))
    (int : ∀ᶠ j in l, ∀ i, IntervalIntegrable (fun t => u j t i) volume a b)
    {v : Term → ℝ} (con : ∀ i, Tendsto
      (fun j => rescale n (K j) (fun k => timePair a b η (fun t => u j t k)) i) l (𝓝 (v i)))
    {x : ℝ} (cx : Tendsto
      (fun j => Scaling.weight (K j) n * timePair a b η' (testedCumulant (g j) (W j) f (s j))) l (𝓝 x)) :
    -x = limiting n v := by
  refine tendsto_nhds_unique cx.neg ((tested_limit growth n
    (u := fun j k => timePair a b η (fun t => u j t k)) con).congr' ?_)
  filter_upwards [growth.eventually (eventually_ge_atTop 1),hs,split,int] with j hj sj dj ij
  have eq (t) (ht : t ∈ Icc a b) :
      HasDerivAt (testedCumulant (g j) (W j) f (s j)) (tested n (K j) (u j t)) t := by
    have dt := dj t ht
    unfold Contractions at dt
    rw [← sj, dt.tested_eq]
    exact (finite_hierarchy hj (p j) h lo hi (r j) (inside ht) (s j)).2
  rw [← weak_time test hab eq ij,mul_neg]

end KacLandau.Hierarchy
end
