import KacLandau.HierarchyAdjointTests
import KacLandau.HierarchyRealized

/-! # The fourteen weighted integrals, including derivatives on the test

The first statement works for arbitrary mixed-test limits with bounded
symmetric slices. The second evaluates all the limiting integrals on the
representative of the collision-walk realization. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Compactness Scaling Duality

variable {R : ℕ} {T γ M c : ℝ} {p q : Fin R} {s : Labels R}
    {f : Curve} {a : ScalarField} {U : ℝ → Config R → ℝ}
    {Φ : Family} {σ : ℕ → ℕ} {v : Levels}

theorem adjoint_terms (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T) (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (w : TestsLimit f T Φ σ v) (sv : Slices T v) (m : ∀ N, Slices T (unscaled f Φ N))
    (u : SmoothTest U) (l : Term) :
    let J := adjoint γ f a p q U
    Tendsto (fun b => rescale s.card (σ b)
      (termsOf p q s (spatialTable f T J (unscaled f Φ (σ b)))) l) atTop
        (𝓝 (termsOf p q s (spatialTable f T J v) l)) :=
  reduced_terms (h.reference moment).toRegular hp hq d w sv m
    (fun k => (adjoint_test h info moment z d u k).reduces) l

theorem zero_table {C : Data R} (diag : ∀ i t, C (.edge i i) t = 0)
    (van : ∀ k t, Finset.Nonempty t → C k t = 0) (p q : Fin R) (s : Labels R) (l : Term) :
    termsOf p q s C l = 0 := by
  have y (k : Kind R) (t : Labels R) : C k (insert p t) = 0 := van _ _ (Finset.insert_nonempty _ _)
  have e (t : Labels R) : keep p C t = 0 :=
    Finset.sum_eq_zero fun i hi => van _ _ ⟨i,hi⟩
  cases l <;> simp [termsOf,outer,one,two,down,shift,e,y]
  · exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun _ _ => van _ _ ⟨i,hi⟩
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  by_cases b : i = j
  · simp [b,diag]
  rw [van _ _ ⟨j,Finset.mem_erase.mpr ⟨Ne.symm b,hj⟩⟩,van _ _ ⟨i,Finset.mem_erase.mpr ⟨b,hi⟩⟩,add_zero]

theorem adjoint_zero (γ : ℝ) (f : Curve) (a : ScalarField) (T c : ℝ) (p q : Fin R) (s : Labels R)
    (U : ℝ → Config R → ℝ) (l : Term) :
    termsOf p q s (spatialTable f T (adjoint γ f a p q U) (traceProfile c)) l = 0 := by
  refine zero_table (fun i t => ?_) (fun k t ht => ?_) p q s l
  · simp [spatialTable,adjoint]
  simp [spatialTable,traceProfile,(Finset.card_pos.mpr ht).ne']

variable {F : Ensemble} {k : ℕ} {φ : Velocity → ℝ} {A : ℝ}

theorem fourteen_limits (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (z : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < A) (b : ∀ v, |φ v| ≤ A) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      StrongProfile f T (physical k A W) ((∫ v, φ v ∂(f T).prob)^k) ∧
      TestsLimit f T (physical k A W) id (traceProfile ((∫ v, φ v ∂(f T).prob)^k)) ∧
      ∀ (R : ℕ) (p q : Fin R) (s : Labels R), p ∉ s → q ∉ s → p ≠ q →
        ∀ U : ℝ → Config R → ℝ, SmoothTest U → ∀ l : Term,
          let J := adjoint γ f a p q U
          Tendsto (fun N => rescale s.card N
            (termsOf p q s (spatialTable f T J (unscaled f (physical k A W) N))) l) atTop (𝓝 0) := by
  obtain ⟨W,y,r,w,_⟩ := hierarchy_limits h sys info moment z hk d bp b
  refine ⟨W,y,r,w,fun R p q s hp hq e U u l => ?_⟩
  have m : ∀ N, Slices T (unscaled f (physical k A W) N) := by
    intro N n
    refine ae_of_all _ fun t => projected_slice (f t).prob (g := signed k A (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ n
    intro ρ x
    unfold signed
    rw [(y N).1]
  have v (c : ℝ) : Slices T (traceProfile c) := fun n => ae_of_all _ fun _ =>
    ⟨measurable_const,⟨|if n = 0 then c else 0|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩
  have j := adjoint_terms h info moment z hp hq e w (v _) m u l
  dsimp only [id] at j
  rw [adjoint_zero] at j
  exact j

end KacLandau.Hierarchy.Rows
end
