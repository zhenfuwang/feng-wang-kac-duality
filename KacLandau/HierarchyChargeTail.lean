import KacLandau.HierarchyChargeMarginal

/-! # The cutoff flux from the full weighted dissipation of the reference law -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

def drag (γ : ℝ) (P : PDF Velocity) (i : Axis) (x : Velocity) :=
  br (driftOrder γ) x * (dx i P.val x / P x)

theorem drag_integrable (h : Horizon γ T M L f a) (tp : 0 < T)
    (info : FiniteFisher γ (f 0)) (i : Axis) :
    Integrable (fun z : ℝ × Velocity => f z.1 z.2 * drag γ (f z.1) i z.2 ^ 2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  obtain ⟨E,_,d⟩ := h.full tp info
  let b : ℕ → Offset := fun n => ⟨shrink n,shrink_pos n⟩
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let W := br (driftOrder γ)
  let X (n : ℕ) (t : ℝ) (x : Velocity) := f t x * (W x * (b n).p (f t) i x)^2
  have wn : Continuous W := br_cont _
  have y (n t x) : 0 ≤ X n t x := mul_nonneg (PDF.nonneg _ _) (sq_nonneg _)
  have r (n t x) : X n t x ≤ (b n).full γ (f t) x := by
    unfold X W
    rw [Offset.full,mul_pow,mul_left_comm,← br_sq]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ((b n).e_le _ _)) (sq_nonneg _)
    exact mul_le_mul (le_add_of_nonneg_right (b n).pos.le)
      ((b n).p_le _ _ _) (sq_nonneg _) ((b n).g_pos _ _).le
  have m (n) : AEStronglyMeasurable (Function.uncurry (X n)) (μ.prod volume) := by
    have z := h.ref.time_p (b n) i
    exact positive_meas (u := X n)
      (fun t ht x => (h.ref.rap.time t ht x).mul
        ((continuousAt_const.mul (z.time t ht x)).pow 2))
      (fun t ht => ((h.ref.rap.space t ht).mul ((wn.mul (z.space t ht)).pow 2)).measurable)
      T volume
  have k (n) : Integrable (Function.uncurry (X n)) (μ.prod volume) ∧
      (∫ z, Function.uncurry (X n) z ∂μ.prod volume) ≤ E := by
    have u := prod_bound (m n) (fun z => y n z.1 z.2) (d (b n)).1
    have l : ∀ᵐ t ∂μ, Integrable (X n t) ∧
        (∫ x, X n t x) ≤ (b n).amount γ (f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,(m n).prodMk_left] with t ht mt
      have a := ((b n).full_rap γ (h.ref.profile ht.1)).integrable
      have g := a.mono_nonneg mt (ae_of_all _ (y n t)) (ae_of_all _ (r n t))
      exact ⟨g,integral_mono g a (r n t)⟩
    exact ⟨(u l).1,(u l).2.trans (d _).2⟩
  refine (integral_limit_bound (u := fun n => Function.uncurry (X n)) (ae_of_all _ fun z => ?_)
    (fun n => (k n).1) (fun n => ae_of_all _ fun z => y n z.1 z.2) (fun n => (k n).2)).1
  by_cases hz : f z.1 z.2 = 0
  · simp only [Function.uncurry,X,hz,zero_mul]
    exact tendsto_const_nhds
  have e := Offset.g_lim (u := b) shrink_lim (f z.1) z.2
  exact ((((tendsto_const_nhds (x := dx i (f z.1).val z.2)).div e hz).const_mul
    (W z.2)).pow 2).const_mul _

end KacLandau.Hierarchy.Exchange
end
