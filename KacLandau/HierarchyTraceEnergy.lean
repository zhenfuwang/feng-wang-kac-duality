import KacLandau.HierarchyTracePartition
import KacLandau.HierarchyEnergyFinal

/-!
# Section 4. The energy identity from fixed scalar time tests

The frozen test may be merely measurable, provided it lies in each of
the spatial L² spaces involved. Its pairing and the mass of its square
have separate time rates. At the diagonal both the weight derivative and
the skew part cancel. The dyadic argument recovers absolute continuity
and the exact energy identity without taking a pointwise time derivative
of a moving test.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {T γ : ℝ} {f : Curve} {C : Levels} {n : ℕ} {a : ScalarField}
  {x y : ℝ} {G : Gradients} {D : ℕ → ℝ → ℝ → ℝ}

def touch (f : Curve) (C : Levels) (n : ℕ) (s t : ℝ) :=
  2 * testPair f C n (C n s) t - normSq (f t).prob (C n s)

theorem touch_self (f : Curve) (C : Levels) (n : ℕ) (s : ℝ) :
    touch f C n s s = levelEnergy f C n s := by
  simp only [touch,testPair,levelEnergy,normSq,sq]
  ring

theorem touch_le {s t : ℝ} (i : MemLp (C n t) 2 (law n (f t).prob))
    (j : MemLp (C n s) 2 (law n (f t).prob)) :
    touch f C n s t ≤ levelEnergy f C n t := by
  have k : Integrable (fun x => C n t x * C n s x) (law n (f t).prob) := i.integrable_mul j
  unfold touch testPair levelEnergy normSq
  rw [← integral_const_mul,← integral_sub (k.const_mul _) j.integrable_sq]
  refine integral_mono ((k.const_mul _).sub' j.integrable_sq) i.integrable_sq fun x => ?_
  nlinarith only [sq_nonneg (C n t x - C n s x)]

/-- Time tests for each fixed spatial profile, not an equation for the
energy. The scalar boundary constants need not be prescribed. -/
structure Frozen (T : ℝ) (f : Curve) (C : Levels) (D : ℕ → ℝ → ℝ → ℝ) : Prop where
  spatial : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, MemLp (C n s) 2 (law n (f t).prob)
  continuous : ∀ n, ∀ s ∈ Icc 0 T, ContinuousOn (touch f C n s) (Icc 0 T)
  time : ∀ n, ∀ s ∈ Icc 0 T, IntervalIntegrable (D n s) volume 0 T
  tested : ∀ n, ∀ s ∈ Icc 0 T, ∃ b, Ramps T (touch f C n s) (D n s) b
  diagonal : ∀ n, Diagonal T (D n)

theorem Frozen.change (h : Frozen T f C D) (p : 0 < T) (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    IntervalIntegrable (D n s) volume x y ∧
    (∫ t in x..y, D n s t) = touch f C n s y - touch f C n s x := by
  have i := h.time n s hs
  obtain ⟨b,r⟩ := h.tested n s hs
  have e := r.pointwise p (h.continuous n s hs) i
  have u : x ∈ Icc 0 T := ⟨hx,hxy.trans hy⟩
  have v : y ∈ Icc 0 T := ⟨hx.trans hxy,hy⟩
  rw [e u,e v,version,version,add_sub_add_left_eq_sub]
  rw [← uIcc_of_le p.le] at u v
  exact ⟨i.mono_set (uIcc_subset_uIcc u v),
    (intervalIntegral.integral_interval_sub_left
      (i.mono_set (uIcc_subset_uIcc (by simp) v))
      (i.mono_set (uIcc_subset_uIcc (by simp) u))).symm⟩

theorem Frozen.increment (h : Frozen T f C D) (p : 0 < T) (n : ℕ) (hy : y ∈ Icc 0 T) :
    IntegrableOn (fun t => D n t t) (Ioc 0 y) ∧
      levelEnergy f C n y = levelEnergy f C n 0 + ∫ t in Ioc 0 y, D n t t := by
  refine diagonal_balance (h.diagonal n) ?_ ?_ hy
  · intro x z hx hxz hz
    have u : x ∈ Icc 0 T := ⟨hx,hxz.trans hz⟩
    have v : z ∈ Icc 0 T := ⟨hx.trans hxz,hz⟩
    obtain ⟨i,e⟩ := h.change p n u hx hxz hz
    refine ⟨x,⟨le_rfl,hxz⟩,i,?_⟩
    rw [e,touch_self]
    exact sub_le_sub (touch_le (h.spatial n z v z v) (h.spatial n x u z v)) le_rfl
  intro x z hx hxz hz
  have u : x ∈ Icc 0 T := ⟨hx,hxz.trans hz⟩
  have v : z ∈ Icc 0 T := ⟨hx.trans hxz,hz⟩
  obtain ⟨i,e⟩ := h.change p n v hx hxz hz
  refine ⟨z,⟨hxz,le_rfl⟩,i.neg,?_⟩
  rw [intervalIntegral.integral_neg,e,touch_self]
  linarith only [touch_le (h.spatial n x u x u) (h.spatial n z v x u)]

theorem Frozen.absolute (h : Frozen T f C D) (p : 0 < T) (n : ℕ) :
    AbsolutelyContinuousOnInterval (levelEnergy f C n) 0 T := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr
    (h.increment p n (right_mem_Icc.mpr p.le)).1
  have c : AbsolutelyContinuousOnInterval (fun _ => levelEnergy f C n 0) 0 T :=
    contDiffOn_const.absolutelyContinuousOnInterval
  refine (c.add (i.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).congr ?_
  rw [uIcc_of_le p.le]
  intro t ht
  simp only [Pi.add_apply,intervalIntegral.integral_of_le ht.1]
  exact (h.increment p n ht).2.symm

/-- The rate on the diagonal is a spatial identity. In the classical
gradient case it is the previously proved test_cancellation. -/
theorem Frozen.balance (h : Frozen T f C D) (p : 0 < T)
    (grad : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), FiniteGradient γ (f t).prob (G n t))
    (cancel : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), D n t t = energyRate γ f a C G n t) :
    EnergyBalance γ T f a C G := by
  refine ⟨fun n t ht => h.spatial n t ht t ht,grad,?_,?_⟩
  · intro n
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (h.increment p n (right_mem_Icc.mpr p.le)).1.congr (cancel n)
  intro n t ht
  rw [(h.increment p n ht).2]
  exact congrArg (_ + ·) (integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) (cancel n)))

end KacLandau.Hierarchy.Trace
end
