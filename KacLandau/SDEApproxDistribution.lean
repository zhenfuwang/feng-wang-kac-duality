import KacLandau.SDEApproxPath

/-!
# Identification of the coordinate process

Compactly supported observables identify all marginals of the path
law. A continuous history observable pulls back to a measurable past
test on the driving space at each mesh level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {γ M s T : ℝ} {φ : Config n → ℝ}

theorem trajectory_limit (l : Tendsto (pathLaw n P γ) subnet (𝓝 Q))
    {f : Trajectory n → ℝ} (c : Continuous f) {C : ℝ} (b : ∀ r, ‖f r‖ ≤ C) :
    Tendsto (fun m => ∫ r, f (trajectory γ m r) ∂space n P)
      subnet (𝓝 (∫ r, f r ∂(Q : Measure (Trajectory n)))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp l
    (BoundedContinuousFunction.ofNormedAddCommGroup f c C b)
  refine h.congr fun m => ?_
  exact integral_map (trajectory_meas γ m).aemeasurable c.measurable.aestronglyMeasurable

structure PathSolution (γ T M : ℝ) (P : PDF Velocity) (Q : ProbabilityMeasure (Trajectory n))
    (F : ℝ → PDF (Config n)) : Prop where
  limit : Tendsto (pathLaw n P γ) subnet (𝓝 Q)
  law : ∀ t, MeasurePreserving (eval t) (Q : Measure (Trajectory n)) (F t).prob
  cap : ∀ t x, F t x ≤ M^n
  exchangeable : ∀ t, Exchangeable (F t).prob
  equation : IntegratedWeak (landauMaster γ n) T (P.tensor n) F

theorem exists_path_solution (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ v, P v ≤ M) (n : ℕ) :
    ∃ (Q : ProbabilityMeasure (Trajectory n)) (F : ℝ → PDF (Config n)),
      PathSolution γ T M P Q F := by
  obtain ⟨Q,l⟩ := path_limit P γ n
  obtain ⟨F,g,a⟩ := process_limit lo hi p b h n
  refine ⟨Q,F,l,fun t => ⟨(eval_cont t).measurable,?_⟩,fun t => (a t).1,
    fun t => (a t).2.1,g⟩
  let μ := (Q : Measure (Trajectory n))
  have : IsProbabilityMeasure (μ.map (eval t)) :=
    (Measure.isProbabilityMeasure_map_iff (eval_cont t).measurable.aemeasurable).mpr inferInstance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have c : Continuous (f : Config n → ℝ) := f.continuous
  have k := f.hasCompactSupport
  obtain ⟨C,u⟩ := k.exists_bound_of_continuous c
  rw [integral_map (eval_cont t).measurable.aemeasurable c.measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique (trajectory_limit l (c.comp (eval_cont t))
    (fun r => u (eval t r))) ((a t).2.2.2 f c.measurable (c.integrable_of_hasCompactSupport k))

def raw (γ : ℝ) (m : ℕ) (r : Sample n) : Trajectory n :=
  fun t => walk γ m r.1 r.2 ((schedule n).count m t)

theorem raw_meas (γ : ℝ) (m : ℕ) : Measurable (raw (n := n) γ m) := by
  let embed (v : ℕ → Config n) : Trajectory n := fun t => v ((schedule n).count m t)
  have c : Continuous embed := continuous_pi fun _ => continuous_apply _
  exact c.measurable.comp (Measurable.of_eval fun k => walk_meas γ m k)

def pastTest (γ : ℝ) (v : Test (Trajectory n)) (m : ℕ) := v.comp (raw_meas γ m)

def Before (s : ℝ) (v : Test (Trajectory n)) : Prop :=
  ∀ r q, (∀ t, t ≤ s → eval t r = eval t q) → v r = v q

theorem pull_past {v : Test (Trajectory n)} (γ : ℝ) (e : Before s v) :
    Past s (pastTest γ v) := by
  intro m x p q h
  apply e
  intro t ht
  exact walk_adapted γ m x p q _ fun u hu => h u (hu.trans
    (by exact_mod_cast count_mono n m ht))

variable {F : ℝ → PDF (Config n)} {v : Test (Trajectory n)}

theorem PathSolution.continuous_correlation (a : PathSolution γ T M P Q F)
    (cv : Continuous v.val) (t : ℝ) (c : Continuous φ) (k : HasCompactSupport φ) :
    correlation P γ (pastTest γ v) φ t =
      ∫ r, φ (eval t r) * v r ∂(Q : Measure (Trajectory n)) := by
  obtain ⟨C,u⟩ := k.exists_bound_of_continuous c
  have b (r : Trajectory n) : ‖φ (eval t r) * v r‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (v.norm_le _)).trans (u _)
  exact (trajectory_limit a.limit ((c.comp (eval_cont t)).mul cv) b).limUnder_eq

end KacLandau.SDE.Approx
end
