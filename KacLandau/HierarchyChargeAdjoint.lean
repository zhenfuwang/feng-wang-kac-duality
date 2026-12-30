import KacLandau.HierarchyChargeProduct
import KacLandau.HierarchyChargeWeak

/-! # The exchange drift divergence of an arbitrary distributional level

The tested identity uses a single representative for all test functions.
Only the test side is differentiated. The distinguished velocity can be
any coordinate, with the remaining coordinates treated as parameters.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u w : X × Velocity → ℝ} {B : ℝ}

theorem size_lp (s : Slice γ M L P) : MemLp size 2 P.prob := by
  refine (memLp_two_iff_integrable_sq size_cont.measurable.aestronglyMeasurable).mpr ?_
  have b := s.lower_int ((by norm_num : (4:ℝ) ≤ 6).trans (momentOrder_ge _))
  exact b.congr (ae_of_all _ fun x => by
    change br 4 x = size x ^ 2
    norm_num [br])

theorem charge_bounded (s : Slice γ M L P) (e : ε ∈ Ioc 0 1)
    {g : Velocity → ℝ} (m : Measurable g) (b : ∀ y, |g y| ≤ B) (x : Velocity) :
    |applyCharge γ ε P g x| ≤ price M L * size x * B := by
  have bp := (abs_nonneg _).trans (b 0)
  obtain ⟨i,d⟩ := charge_weight s e x
  have q (y) : |charge γ ε (x-y) * g y| ≤ charge γ ε (x-y) * size y * B := by
    have h := (charge_bounds (x-y) s.lo s.hi e.1).1
    rw [abs_mul,abs_of_nonneg h,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((b y).trans
      (le_mul_of_one_le_left bp (by unfold size kinetic; nlinarith))) h
  have l : Measurable (fun y => charge γ ε (x-y) * g y) := by
    have k := charge_meas γ ε
    fun_prop
  have a := i.mul_const B
  have t := a.mono' l.aestronglyMeasurable (ae_of_all _ fun y => by
    simpa only [Real.norm_eq_abs] using q y)
  exact abs_integral_le_integral_abs.trans ((integral_mono t.abs a q).trans
    ((integral_mul_const _ _).trans_le (mul_le_mul_of_nonneg_right d bp)))

def against (γ : ℝ) (P : PDF Velocity) (w : X × Velocity → ℝ) (z : X × Velocity) :=
  cBar γ (fun y => P y * w (z.1,y)) z.2

theorem tested_limit (s : Slice γ M L P) (m : Measurable u) (i : MemLp u 2 (μ.prod P.prob))
    (n : Measurable w) (j : MemLp w 2 (μ.prod P.prob)) (b : ∀ z, |w z| ≤ B)
    (p : ∀ x, Spatial γ (fun y => P y * w (x,y))) :
    Tendsto (fun k => ∫ z, -onSlot γ (shrink k) P u z * w z ∂μ.prod P.prob)
      atTop (𝓝 (∫ z, u z * against γ P w z ∂μ.prod P.prob)) := by
  have c := ((size_lp s).comp_measurePreserving
    (measurePreserving_snd (μ := μ) (ν := P.prob))).const_mul (price M L)
  have d := i.abs.integrable_mul (c.mul_const B)
  have h (k : ℕ) : shrink k ∈ Ioc (0:ℝ) 1 := ⟨shrink_pos k,shrink_le k⟩
  have a := tendsto_integral_of_dominated_convergence
    (μ := μ.prod P.prob) (F := fun k z => -(u z * onSlot γ (shrink k) P w z))
    (f := fun z => u z * against γ P w z) _
    (fun k => (m.mul (slot_meas _ _ P n)).neg.aestronglyMeasurable) d
    (fun k => ae_of_all _ fun z => by
      simp only [Real.norm_eq_abs,abs_neg,abs_mul]
      exact mul_le_mul_of_nonneg_left (charge_bounded s (h k)
        (n.comp measurable_prodMk_left) (fun y => b (z.1,y)) z.2) (abs_nonneg _))
    (ae_of_all _ fun z => by
      simpa only [mul_neg,neg_neg,onSlot,against] using
        ((charge_test (u := fun y => w (z.1,y)) (p z.1) z.2).const_mul (u z)).neg)
  refine a.congr fun k => ?_
  simp only [neg_mul,integral_neg,slot_flip s (h k) m i n j]

/-- Distributional realization of div b * (P u) in one velocity.
The estimate is independent of the number of spectator coordinates. -/
theorem divergence_weak (s : Slice γ M L P) (m : Measurable u)
    (i : MemLp u 2 (μ.prod P.prob)) :
    ∃ v : X × Velocity → ℝ, Measurable v ∧ MemLp v 2 (μ.prod P.prob) ∧
      (∫ z, v z ^ 2 ∂μ.prod P.prob) ≤ price M L ^ 2 * ∫ z, u z ^ 2 ∂μ.prod P.prob ∧
      ∀ (w : X × Velocity → ℝ) (B : ℝ), Measurable w → (∀ z, |w z| ≤ B) →
        (∀ x, Spatial γ (fun y => P y * w (x,y))) →
        (∫ z, v z * w z ∂μ.prod P.prob) = ∫ z, u z * against γ P w z ∂μ.prod P.prob := by
  have l (k : ℕ) := slot_schur s (ε := shrink k) ⟨shrink_pos k,shrink_le k⟩ m i
  obtain ⟨v,a,b,c,d⟩ := weighted_cluster
    (V := fun k => -onSlot γ (shrink k) P u)
    (mul_nonneg (sq_nonneg (price M L)) (integral_nonneg
      (μ := μ.prod P.prob) (fun z => sq_nonneg (u z)))) (fun k =>
        ⟨(l k).1.neg,by simpa only [Pi.neg_apply,neg_sq] using (l k).2⟩)
  refine ⟨v,a,b,c,fun w B n f p => ?_⟩
  have j : MemLp w 2 (μ.prod P.prob) :=
    MemLp.of_bound n.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact f z)
  exact tendsto_nhds_unique (d w j) ((tested_limit s m i n j f p).mono_left subnet_le)

end KacLandau.Hierarchy.Exchange
end
