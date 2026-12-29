import KacLandau.SDEContinuityVersion

/-! # Joint measurability of the modified particle paths -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} {γ : ℝ} {φ : Config n → ℝ}

private theorem index_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : ℕ → A → B) (g : A → ℕ) (i : ∀ k, Measurable (f k)) (j : Measurable g) :
    Measurable (fun q => f (g q) q) := by
  have m : Measurable (fun r : ℕ × A => f r.1 r.2) :=
    measurable_from_prod_countable_right fun k => i k
  exact m.comp (j.prodMk measurable_id)

theorem smoothed_joint (v : Test (Config n)) :
    Measurable (fun r : ℝ × Trajectory n => smoothed v r.1.toNNReal r.2) := by
  let f (m k : ℕ) (r : ℝ × Trajectory n) := v (eval (GridLimit.tick m k) r.2)
  let g (m : ℕ) (r : ℝ × Trajectory n) := GridLimit.idx m r.1.toNNReal
  have i (m k) : Measurable (f m k) :=
    v.meas.comp ((eval_cont _).measurable.comp measurable_snd)
  have j (m) : Measurable (g m) := by
    have a : Monotone (fun x : ℝ => ⌊x⌋₊) := fun _ _ e => Nat.floor_mono e
    exact a.measurable.comp
      (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp
        measurable_fst).mul_const _)
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun m r => f m (g m r) r)
    (fun m => (index_meas (f m) (g m) (i m) (j m)).stronglyMeasurable)).measurable

theorem recover_joint (k : ℕ) :
    Measurable (fun r : ℝ × Trajectory n => recover k r.1.toNNReal r.2) := by
  have e (i : Fin n) : Measurable (fun q : ℝ × Trajectory n => fun j : Axis =>
      smoothed (probe k (i,j)) q.1.toNNReal q.2 * (2 * width k) - width k) :=
    Measurable.of_eval fun j => ((smoothed_joint (probe k (i,j))).mul_const
      (2 * width k)).sub_const (width k)
  exact Measurable.of_eval fun i => (WithLp.measurable_toLp 2 _).comp (e i)

theorem velocity_joint :
    Measurable (fun r : ℝ × Trajectory n => velocity r.1.toNNReal r.2) :=
  index_meas (fun k (r : ℝ × Trajectory n) => recover k r.1.toNNReal r.2)
    (fun r => level r.2) recover_joint (level_meas.comp measurable_snd)

theorem generator_meas (d : ContDiff ℝ 2 φ) : Measurable (generator γ n φ) := by
  have e : generator γ n φ = master γ n φ :=
    (funext (generator_eq_master γ φ)).trans (master_eq γ d).symm
  rw [e]
  refine Finset.measurable_fun_sum _ fun l _ => ?_
  have c : Continuous (angular l φ) := by
    rw [show angular l φ = curvature l φ from funext fun x => angular_eq l φ x d]
    exact curvature_cont l φ d
  exact (((rel_cont l).norm.measurable.pow_const γ).mul c.measurable).div_const _

end KacLandau.SDE.Approx
end
