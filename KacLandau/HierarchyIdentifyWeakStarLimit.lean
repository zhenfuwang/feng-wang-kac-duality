import KacLandau.HierarchyIdentifyWeakStarExtension

/-! # Identification for any fixed dual realization with the finite hierarchy bounds -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


open Duality
variable {φ : Velocity → ℝ} {k : ℕ} {B : ℝ} {W : ∀ N, ℝ → Test (Config N)}
    {σ : ℕ → ℕ}

/-- No choice of the realizing sequence or of the extracted levels is required.
The finite spatial identity supplies each local equation and the scalar trace. -/
theorem cluster_equation (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (y : IsDual γ T (observable k c bp bd) W)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r))
    (vc : ∀ r, Cap (times T) volume (lift f (v r)) L) :
    Physical.Distributional γ T f a v ∧
      Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) ((∫ x, φ x ∂(f T).prob)^k) := by
  have s : PatchIdentity γ f a W k B := spatial_identity
  have b : bounded f T v := fun r => ⟨_,vc r⟩
  have sym : Symmetric f T v := symmetric (positive_reference h mom) bp y w vc
  exact ⟨identified h info mom tp sp me vc sym
    (s.local_limit h info mom tp c bp bd y growth w b cap),
    scalar_ramps h info mom tp sp me vc sym
      (s.zero_trace h info mom tp c bp bd y growth w b cap fun i => Fin.elim0 i)⟩

theorem weak_star (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (y : IsDual γ T (observable k c bp bd) W)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (n : ℕ) (hn : 0 < n) :
    WeakStarZero T (fun t => law n (f t).prob)
      (Compactness.scaled f (physical k B W) n) := by
  refine ScalarPair.extension (cap n) (fun N => ae_of_all _ fun t => ?_) ?_
  · exact (projected_control (ν := (f t).prob) (Φ := signed k B (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const)
      (physical_bound k bp _) (fun ρ x => by unfold signed; rw [(y N).1]) n).2.1
  intro G i
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,q⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,d,sp,me,vc,l⟩ := joint_extraction (h.reference mom).toRegular
    (fun n i => Compactness.scaled f (physical k B W) n (ψ i)) (fun n i => cap n (ψ i))
  have w : TestsLimit f T (physical k B W) (ψ ∘ θ) v := l
  obtain ⟨a,r⟩ := cluster_equation h info mom tp c bp bd y cap (e.comp d) w sp me vc
  have sym : Symmetric f T v := symmetric (positive_reference h mom) bp y w vc
  have pz := Physical.Direct.positive_levels a h info mom tp me (uniform sp vc) sym
  have z := profile_of_positive pz h info mom tp me (uniform sp vc) r
  have p := tests_congr w (fun n => (z n).mono fun _ ht => ht.symm) n G i
  simp only [Compactness.timePair,traceProfile,ite_eq_right hn.ne',zero_mul,integral_zero] at p
  obtain ⟨b,hb⟩ := (p.eventually_mem hs).exists
  exact q (θ b) hb

end KacLandau.Hierarchy.Exchange.Identify
end
