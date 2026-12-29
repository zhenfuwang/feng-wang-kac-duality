import KacLandau.HierarchyBridgeLocal

/-!
# Subsequence identification using spatial data only

The finite spatial decomposition is independent of the weakly convergent
subsequence. On a candidate limiting representative we need regularity
and the integrated weak equation, but neither a boundary condition nor
scalar convergence for a different testing law.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality

variable {T γ B A M : ℝ} {k n : ℕ} {f : Curve} {a : ScalarField} {φ : Velocity → ℝ}
    {v C : Levels} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem bounded_of_representative (h : Regular f a) (u : Trace.Integrated γ T f a C)
    (joint : ∀ n, Rows.Joint (C n))
    (b : ∀ n, ∀ᵐ t ∂Trace.period T, MemLp (v n t) 2 (law n (f t).prob) ∧
      levelEnergy f v n t ≤ A^2)
    (e : ∀ n, ∀ᵐ t ∂Trace.period T, C n t =ᵐ[law n (f t).prob] v n t) :
    bounded f T C := by
  intro n
  refine ⟨A,?_,?_,?_⟩
  · unfold Trace.period
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact Rows.lift_meas h (joint n)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨m,L,r⟩ := u.slices n t ht
    exact lift_slice _ _ _ m (MemLp.of_bound m.aestronglyMeasurable L (ae_of_all _ r))
  filter_upwards [b n,e n] with t bt et
  rw [lift_mass]
  exact (integral_congr_ae (et.pow_const 2)).trans_le bt.2

def Representatives (γ T : ℝ) (f : Curve) (a : ScalarField)
    (W : ∀ N, ℝ → Test (Config N)) (k : ℕ) (B A : ℝ) :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ v : Levels,
    (∀ n, ∀ᵐ t ∂Trace.period T, MemLp (v n t) 2 (law n (f t).prob) ∧
      levelEnergy f v n t ≤ A^2) →
    TestsLimit f T (Trace.family k B W) σ v →
    ∃ C : Levels, Trace.Integrated γ T f a C ∧ (∀ n, Rows.Joint (C n)) ∧
      ∀ n, ∀ᵐ t ∂Trace.period T, C n t =ᵐ[law n (f t).prob] v n t

theorem admissible (h : Regular f a) (t : 0 < T)
    (pos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < f t x)
    (bp : 0 < B) (cap : ∀ m N, Cap (Trace.period T) volume
      (lift f (Compactness.scaled f (Trace.family k B W) m N)) A)
    (fields : ∀ n, 0 < n → FieldsFor γ T f a W k B id n)
    (reps : Representatives γ T f a W k B A) :
    Trace.Admissible γ T f a W B A k := by
  intro σ growth v b w
  obtain ⟨C,u,j,e⟩ := reps σ growth v b w
  refine ⟨C,u,e,fun n hn => ?_⟩
  refine local_tests h t pos bp hn growth (tests_congr w e)
    (bounded_of_representative h u j b e) cap ?_
  obtain ⟨R,p,q,S,eq,hp,hq,d,field⟩ := fields n hn
  refine ⟨R,p,q,S,eq,hp,hq,d,fun g m c => ?_⟩
  obtain ⟨P,G,l,ad,r⟩ := field g m c
  exact ⟨P,G,l,ad,fun s hs => growth.tendsto_atTop.eventually (r s hs)⟩

theorem sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (t : 0 < T)
    (pos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < f t x)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (r : ∀ N, Represents γ T (observable k c bp bd N) (W N))
    (cap : ∀ m N, Cap (Trace.period T) volume
      (lift f (Compactness.scaled f (Trace.family k B W) m N)) A)
    (fields : ∀ m, 0 < m → FieldsFor γ T f a W k B id m)
    (reps : Representatives γ T f a W k B A) (pn : 0 < n)
    (g : ℝ → Config n → ℝ) (i : MixedTest (Trace.period T) volume (lift f g)) :
    Tendsto (fun N => ∫ t, Compactness.timePair f
      (Compactness.scaled f (Trace.family k B W) n N) g t ∂Trace.period T) atTop (𝓝 0) :=
  Trace.hierarchy_sequence h info moment t c bp bd r cap
    (admissible (h.reference moment).toRegular t pos bp cap fields reps) pn g i

end KacLandau.Hierarchy.Bridge
end
