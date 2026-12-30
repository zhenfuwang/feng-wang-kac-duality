import KacLandau.HierarchyPhysicalEquation

/-! # Lemma 4.5 for distributional solutions with a uniform weighted bound -/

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


def Uniform (f : Curve) (T : ℝ) (v : Levels) (A : ℝ) :=
  ∀ n, ∀ᵐ t ∂times T, MemLp (v n t) 2 (law n (f t).prob) ∧
    (∫ x, v n t x ^ 2 ∂law n (f t).prob) ≤ A^2

theorem Uniform.spatial (b : Uniform f T v A) : Rows.Spatial f T v :=
  fun n => (b n).mono fun _ h => h.1

theorem Uniform.cap (b : Uniform f T v A) (h : Regular f a) (m : ∀ r, Rows.Joint (v r)) :
    ∀ r, Cap (times T) volume (lift f (v r)) A := by
  intro n
  have z := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  have k := Rows.lift_meas (T := T) h (m n)
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at z k
  refine ⟨k,?_,?_⟩
  · filter_upwards [b n,z] with t ht mt
    exact lift_slice f _ _ ((m n).at_time mt.1) ht.1
  exact (b n).mono fun t ht => (lift_mass _ _ _).le.trans ht.2

theorem Distributional.system (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Uniform f T v A) : LinearSystem γ T f a v := by
  have r := b.cap (h.reference mom).toRegular m
  exact (q.weak h info mom tp b.spatial m r).localize h info mom tp b.spatial m r

theorem Distributional.positive_levels (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Uniform f T v A) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 :=
  (q.system h info mom tp m b).unique h info mom tp b.spatial m
    (b.cap (h.reference mom).toRegular m)

/-- Zero terminal data at all orders imply the zero solution. -/
theorem Distributional.unique (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Uniform f T v A)
    (r : Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) 0) :
    ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 :=
  (q.system h info mom tp m b).all_levels h info mom tp b.spatial m
    (b.cap (h.reference mom).toRegular m) r

theorem Distributional.differential (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Uniform f T v A)
    (hn : 0 < n) {D : System f T n} {p : Positive f a} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => ∫ s in Ioc t T, (D.frames l j).differential s) atTop (𝓝 0) :=
  (q.system h info mom tp m b).differential h info mom tp b.spatial m
    (b.cap (h.reference mom).toRegular m) hn e l

theorem Distributional.nonnegative (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Uniform f T v A)
    (hn : 0 < n) {D : System f T n} {p : Positive f a} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n) : D.nonnegativeTails l := by
  filter_upwards [q.differential h info mom tp m b hn e l] with t ht ε he
  exact (ht.eventually (le_mem_nhds (neg_lt_zero.mpr he))).frequently

end Physical

end KacLandau.Hierarchy.Exchange
end
