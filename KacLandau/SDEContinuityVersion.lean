import KacLandau.SDEContinuityTest

/-!
# A continuous modification of the full particle system

Apply the fourth-moment argument to a countable family of localized
coordinate functions. The initial energy selects a common cutoff for
all particles and coordinates. Agreement at each time follows from
conservation of energy at that time.
-/

noncomputable section
open MeasureTheory Set Filter KacLandau.MaxwellMolecules
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

def width (k : ℕ) := (k:ℝ) + 3

def observable (k : ℕ) (i : Index n) (x : Config n) :=
  shellCut k x * ((coord i x + width k)/(2 * width k))

theorem observable_smooth (k : ℕ) (i : Index n) :
    ContDiff ℝ 2 (observable k i) :=
  (shellCut_smooth k).mul (((coord i).contDiff.add contDiff_const).div_const _)

theorem observable_support (k : ℕ) (i : Index n) : HasCompactSupport (observable k i) :=
  (shellCut_support k).mul_right

def probe (k : ℕ) (i : Index n) : Test (Config n) where
  val := observable k i
  meas := (observable_smooth _ _).continuous.measurable
  bound x := by
    by_cases e : energy x ≤ (k:ℝ) + 2
    · have p : 0 < width k := by unfold width; positivity
      have a : |coord i x| ≤ width k := by
        refine (axis_bound _ _).trans ((norm_le_size _).trans ?_)
        have h := size_le_scale i.1 x
        unfold scale at h
        change size (x i.1) ≤ (k:ℝ) + 3
        linarith
      have r : (coord i x + width k)/(2 * width k) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(abs_le.mp a).2]
      exact ⟨mul_nonneg (shellCut_nn _ _)
        (div_nonneg (by linarith [(abs_le.mp a).1]) (by positivity)),
        (mul_le_of_le_one_right (shellCut_nn _ _) r).trans (shellCut_le _ _)⟩
    have z : shellCut k x = 0 := by
      apply (shellBump k).zero_of_le_dist
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
      exact (not_le.mp e).le
    simp [observable,z]

def level (q : Trajectory n) := ⌈energy (eval 0 q)⌉₊

theorem level_meas : Measurable (level (n := n)) :=
  (show Monotone (fun x : ℝ => ⌈x⌉₊) from fun _ _ h => Nat.ceil_mono h).measurable.comp
    (energy_cont.comp (eval_cont 0)).measurable

def recover (k : ℕ) (t : ℝ≥0) (q : Trajectory n) : Config n :=
  fun i => WithLp.toLp 2 (fun j =>
    smoothed (probe k (i,j)) t q * (2 * width k) - width k)

def velocity (t : ℝ≥0) (q : Trajectory n) : Config n := recover (level q) t q

theorem recover_meas (k : ℕ) (t : ℝ≥0) : Measurable (recover (n := n) k t) := by
  have e (i : Fin n) : Measurable (fun q : Trajectory n => fun j : Axis =>
      smoothed (probe k (i,j)) t q * (2 * width k) - width k) :=
    Measurable.of_eval fun j => ((smoothed_meas (probe k (i,j)) t).mul_const
      (2 * width k)).sub_const (width k)
  exact Measurable.of_eval fun i => (WithLp.measurable_toLp 2 _).comp (e i)

private theorem selection {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : ℕ → A → B) (g : A → ℕ) (i : ∀ k, Measurable (f k)) (j : Measurable g) :
    Measurable (fun q => f (g q) q) := by
  have m : Measurable (fun r : ℕ × A => f r.1 r.2) :=
    measurable_from_prod_countable_right fun k => i k
  exact m.comp (j.prodMk measurable_id)

theorem velocity_meas (t : ℝ≥0) : Measurable (velocity (n := n) t) :=
  selection (fun k => recover k t) level (fun k => recover_meas k t) level_meas

theorem PathSolution.velocity_cont (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    ∀ᵐ q ∂(Q : Measure (Trajectory n)), Continuous (fun t => velocity t q) := by
  have u (k : ℕ) (i : Index n) := (a.smoothed_test b h lo hi (probe k i)
    (observable_smooth _ _) (observable_support _ _)).1
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (u k)] with q hq
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    ((hq (level q) (i,j)).mul continuous_const).sub continuous_const)

theorem PathSolution.velocity_eq (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1) (t : ℝ≥0) :
    velocity t =ᵐ[(Q : Measure (Trajectory n))] eval t := by
  have u (k : ℕ) (i : Index n) := (a.smoothed_test b h lo hi (probe k i)
    (observable_smooth _ _) (observable_support _ _)).2 t
  filter_upwards [ae_all_iff.mpr fun k => ae_all_iff.mpr (u k),a.conservation_at t] with q hq h0
  have e : energy (eval t q) = energy (eval 0 q) := congrArg Prod.fst h0
  have k : shellCut (level q) (eval t q) = 1 := by
    apply (shellBump _).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _),e]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  funext i
  apply PiLp.ext
  intro j
  change smoothed (probe (level q) (i,j)) t q * (2 * width (level q)) -
    width (level q) = eval t q i j
  rw [← hq]
  change observable _ _ _ * _ - _ = _
  rw [observable,k,one_mul,div_mul_cancel₀ _ (by unfold width; positivity),add_sub_cancel_right]
  rfl

end KacLandau.SDE.Approx
end
