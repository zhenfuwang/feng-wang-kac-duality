import KacLandau.SDEApproxProblem

/-!
# Conservation on the limiting path space

For each fixed time the equality of the collision invariants passes to
the limit by a bounded continuous test. A coordinatewise modification
enforces both identities simultaneously without assuming sample continuity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {Q : ProbabilityMeasure (Trajectory n)}
  {F : ℝ → PDF (Config n)} {γ M T : ℝ}

def totals (x : Config n) := (energy x,momentum x)

theorem totals_cont : Continuous (totals (n := n)) := by
  unfold totals momentum
  fun_prop

theorem PathSolution.conservation_at (a : PathSolution γ T M P Q F) (t : ℝ) :
    ∀ᵐ r ∂(Q : Measure (Trajectory n)), totals (eval t r) = totals (eval 0 r) := by
  let f (r : Trajectory n) := min 1 ‖totals (eval t r) - totals (eval 0 r)‖
  have c : Continuous f := continuous_const.min (((totals_cont.comp
    (eval_cont t)).sub (totals_cont.comp (eval_cont 0))).norm)
  have p (r) : 0 ≤ f r := le_min zero_le_one (norm_nonneg _)
  have b (r) : ‖f r‖ ≤ 1 := by rw [Real.norm_of_nonneg (p r)]; exact min_le_left _ _
  have v (m : ℕ) (r : Sample n) (u : ℝ) :
      totals (eval u (trajectory γ m r)) = totals r.1 :=
    Prod.ext (process_invariants γ m u r).2 (process_invariants γ m u r).1
  have l := trajectory_limit a.limit c b
  have z : (∫ r, f r ∂(Q : Measure (Trajectory n))) = 0 := by
    refine tendsto_nhds_unique l (tendsto_const_nhds.congr fun m => ?_)
    simp [f,v]
  have i : Integrable f (Q : Measure (Trajectory n)) :=
    (integrable_const 1).mono' c.aestronglyMeasurable (ae_of_all _ b)
  filter_upwards [(integral_eq_zero_iff_of_nonneg p i).mp z] with r hr
  by_contra h
  exact (lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))).ne' hr

def version (t : ℝ) (r : Trajectory n) :=
  if totals (eval t r) = totals (eval 0 r) then eval t r else eval 0 r

theorem version_meas (t : ℝ) : Measurable (version (n := n) t) := by
  exact Measurable.ite (isClosed_eq (totals_cont.comp (eval_cont t))
    (totals_cont.comp (eval_cont 0))).measurableSet (eval_cont t).measurable
      (eval_cont 0).measurable

theorem version_conserves (r : Trajectory n) (t : ℝ) :
    energy (version t r) = energy (version 0 r) ∧
      momentum (version t r) = momentum (version 0 r) := by
  have e : totals (version t r) = totals (version 0 r) := by
    simp only [version,↓reduceIte]
    split_ifs with h
    · exact h
    · rfl
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem PathSolution.version_eq (a : PathSolution γ T M P Q F) (t : ℝ) :
    version t =ᵐ[(Q : Measure (Trajectory n))] eval t := by
  filter_upwards [a.conservation_at t] with r hr
  exact ite_eq_left hr

theorem PathSolution.version_law (a : PathSolution γ T M P Q F) (t : ℝ) :
    HasLaw (version t) (F t).prob (Q : Measure (Trajectory n)) :=
  (a.law t).hasLaw.congr (a.version_eq t)

/-- The particle drift equations, tested against any continuous past
observable and localized on energy balls. -/
theorem PathSolution.particle_drift (a : PathSolution γ T M P Q F)
    (b : 0 < M) (h : ∀ᵐ x, P x ≤ M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (i : Fin n) (j : Axis) (k : ℕ) {s t : ℝ} (p : 0 ≤ s) (l : s ≤ t)
    (w : Test (Trajectory n)) (c : Continuous w.val) (r : Before s w) :
    (∫ q, shellCut k (version 0 q) * (version t q i j - version s q i j) * w q
      ∂(Q : Measure (Trajectory n))) =
      ∫ u in Ioc s t, ∫ q, shellCut k (version 0 q) *
        ((2 / (n:ℝ)) * ∑ y, drift γ (version u q i - version u q y) j) * w q
        ∂(Q : Measure (Trajectory n)) := by
  let f : Config n → ℝ := MaxwellMolecules.coord (i,j)
  have d : ContDiff ℝ 2 f := (MaxwellMolecules.coord (i,j)).contDiff
  have g := (a.martingale b h lo hi s t p l w c r (shellCut k * f)
    ((shellCut_smooth k).mul d) (shellCut_support k).mul_right).2
  refine Eq.trans ?_ (g.trans ?_)
  · apply integral_congr_ae
    filter_upwards [a.version_eq t,a.version_eq s] with q u v
    rw [← u,← v,Pi.mul_apply,Pi.mul_apply,shellCut,shellCut,shellCut,
      (version_conserves q t).1,(version_conserves q s).1,mul_sub]
    rfl
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    apply integral_congr_ae
    filter_upwards [a.version_eq u] with q v
    rw [← v,generator_eq_master,shellCut_mul γ k d,Pi.mul_apply,
      ← generator_eq_master,shellCut,shellCut,(version_conserves q u).1]
    exact congrArg (fun x => shellBump k (energy (version 0 q)) * x * w q)
      (coordinate_generator γ (version u q) i j)

end KacLandau.SDE.Approx
end
