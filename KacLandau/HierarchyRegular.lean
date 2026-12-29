import KacLandau.HierarchyBridgeSequence
import KacLandau.HierarchyRealized

/-!
# Jointly measurable representatives of the hierarchy

Keep the joint measurable version selected by Hilbert-space compactness
while passing from Lebesgue to moving weighted spaces. This allows the
difference of two limits to be used as a mixed test. The profile of the
realized signed dual satisfies the integrated variational equation at
every level, including the nonzero mean at level zero.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy
open Compactness Duality

variable {γ T B c : ℝ} {f : Curve} {a : ScalarField} {Φ : Family}
    {W : ∀ N, ℝ → Test (Config N)} {k : ℕ} {σ : ℕ → ℕ}

theorem trace_integrated (γ T : ℝ) (f : Curve) (a : ScalarField) (c : ℝ) :
    Trace.Integrated γ T f a (traceProfile c) := by
  have r (n s) : Trace.frozenRate γ f a (traceProfile c) n s = 0 :=
    funext fun _ => trace_weakRate _ _ _ _ _ _ _
  have e (n s) : Trace.variation f a (traceProfile c) n s = 0 := by
    funext t
    cases n <;> simp [Trace.variation,weightVariation,traceProfile,tensorDot]
  have q (n s) : testPair f (traceProfile c) n (traceProfile c n s) =
      fun _ => (if n = 0 then c else 0)^2 := by
    funext t
    by_cases h : n = 0 <;> simp [testPair,traceProfile,sq,h]
  refine ⟨fun n _ _ => ⟨measurable_const,‖if n = 0 then c else 0‖,fun _ => le_rfl⟩,
    (trace_variational γ T f a c).gradients,?_,?_,?_,?_,?_⟩
  · intro n s _
    rw [q]
    exact continuousOn_const
  · intro n s _
    rw [r]
    exact intervalIntegrable_const
  · intro n s _
    rw [e]
    exact intervalIntegrable_const
  · intro n s _
    rw [q,r]
    refine ⟨(if n = 0 then c else 0)^2,fun t _ => ?_⟩
    simp
  intro n
  refine ⟨0,integrableOn_zero,ae_of_all _ fun t => ?_⟩
  simp only [Trace.corrected,r,e,Pi.zero_apply,mul_zero,sub_zero,norm_zero]
  exact ⟨continuousWithinAt_const,fun _ _ => le_rfl⟩

theorem unlift_joint (h : Regular f a) {n : ℕ} {z : ℝ × Config n → ℝ}
    (m : Measurable z) : Rows.Joint (unlift f z) := by
  have j := Rows.joint_tensor h n
  unfold Rows.Joint at *
  exact (m.comp ((measurable_subtype_coe.comp (posTime_meas.comp measurable_fst)).prodMk
    measurable_snd)).div j.sqrt

theorem joint_extraction (h : Regular f a) (U : ∀ n, ℕ → ℝ → Config n → ℝ)
    (b : ∀ n j, Cap (times T) volume (lift f (U n j)) B) :
    ∃ (ρ : ℕ → ℕ) (v : Levels), StrictMono ρ ∧ Rows.Spatial f T v ∧
      (∀ n, Rows.Joint (v n)) ∧ (∀ n, Cap (times T) volume (lift f (v n)) B) ∧
      ∀ n (g : ℝ → Config n → ℝ), MixedTest (times T) volume (lift f g) →
        Tendsto (fun j => ∫ t, Compactness.timePair f (U n (ρ j)) g t ∂times T) atTop
          (𝓝 (∫ t, Compactness.timePair f (v n) g t ∂times T)) := by
  obtain ⟨ρ,z,m,d⟩ := compact_l2 (Y := Config) (fun _ => volume)
    (fun n j => lift f (U n j)) b
  have q (n) := unlift_joint h (d n).1
  have aux (n) : ∀ᵐ t ∂times T, MemLp (unlift f (z n) t) 2 (law n (f t).prob) ∧
      (∫ x, unlift f (z n) t x ^ 2 ∂law n (f t).prob) ≤ B^2 := by
    obtain ⟨p,j,_⟩ := d n
    filter_upwards [j.slices,j.bound] with t it bt
    exact unlift_slice f p t it bt
  refine ⟨ρ,fun n => unlift f (z n),m,fun n => (aux n).mono fun _ e => e.1,q,?_,?_⟩
  · intro n
    unfold times
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have y := aux n
    unfold times at y
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at y
    refine ⟨Rows.lift_meas h (q n),?_,?_⟩
    · filter_upwards [y,ae_restrict_mem measurableSet_Ioc] with t ht it
      exact lift_slice _ _ _ ((q n).at_time it.1) ht.1
    filter_upwards [y] with t ht
    rw [lift_mass]
    exact ht.2
  intro n g j
  obtain ⟨_,k,l⟩ := d n
  simp only [unlift_pair,lift_pair f (U n _)]
  exact l.mixed (fun i => b n (ρ i)) k j

def JointRepresentatives (γ T : ℝ) (f : Curve) (a : ScalarField) (Φ : Family) (B : ℝ) :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ v : Levels, Rows.Spatial f T v →
    (∀ n, Cap (times T) volume (lift f (v n)) B) → TestsLimit f T Φ σ v →
    ∃ C : Levels, Trace.Integrated γ T f a C ∧ (∀ n, Rows.Joint (C n)) ∧
      ∀ n, ∀ᵐ t ∂times T, C n t =ᵐ[law n (f t).prob] v n t

theorem representatives_of_tests (h : Regular f a)
    (w : TestsLimit f T Φ id (traceProfile c)) :
    JointRepresentatives γ T f a Φ B := by
  intro ρ m v sp cap l
  have d : TestsLimit f T Φ ρ (traceProfile c) :=
    fun n g i => (w n g i).comp m.tendsto_atTop
  exact ⟨traceProfile c,trace_integrated _ _ _ _ _,fun _ => measurable_const,
    fun n => (TestsLimit_unique l d h cap sp n).mono fun _ e => e.symm⟩

end KacLandau.Hierarchy
end
