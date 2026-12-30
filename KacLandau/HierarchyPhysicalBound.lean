import KacLandau.HierarchyChargeCylinder

/-!
# Physical Landau coefficients on a positive time strip

After clamping time to [s,T] the velocity convolutions and their first
Fréchet derivatives are jointly continuous. We put the derivative on the
Schwartz density, which also handles the Coulomb drift.
-/

noncomputable section
open MeasureTheory Set Filter SchwartzMap
open scoped Topology ContDiff
namespace KacLandau.Hierarchy.PhysicalBound

variable {s T γ M : ℝ} {f : Curve} {a : ScalarField} {K : Velocity → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def clamp (s T t : ℝ) := max s (min t T)

private theorem range (st : s < T) (t : ℝ) : clamp s T t ∈ Icc s T :=
  ⟨le_max_left _ _,max_le st.le (min_le_right _ _)⟩

private theorem joint {S : ℝ → 𝓢(Velocity,E)} {u : ℝ → Velocity → E}
    (c : ContinuousOn S (Ioi 0)) (hs : 0 < s) (T : ℝ)
    (v : ∀ t, 0 < t → (S t : Velocity → E) = u t) :
    Continuous (fun q : ℝ × Velocity => u (clamp s T q.1) q.2) := by
  have g : Continuous (fun q : ℝ × Velocity => clamp s T q.1) := by unfold clamp; fun_prop
  have h : Continuous (fun q : ℝ × Velocity => S (clamp s T q.1)) :=
    c.comp_continuous g (fun _ => hs.trans_le (le_max_left _ _))
  have w := (toBoundedContinuousFunctionCLM ℝ Velocity E).continuous.comp h
  refine (w.eval continuous_snd).congr fun q => ?_
  exact congrFun (v _ (hs.trans_le (le_max_left _ _))) q.2

private theorem dominate {u : ℝ → Velocity → E} (r : TimeRapid u) (hs : 0 < s)
    (st : s < T) (k : Mild K) (x : Velocity) :
    ∃ H : Velocity → ℝ, Integrable H ∧ ∀ t : ℝ, ∀ y : Velocity,
      size y < size x + 1 → ∀ z, ‖K z • u (clamp s T t) (y-z)‖ ≤ H z := by
  obtain ⟨C,c,b⟩ := r.bound 5 s hs T
  refine ⟨_,k.weighted.const_mul (C * (2*(size x+1))^5),fun t y h z => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  have w : size z ≤ 2*(size x+1)*size (y-z) := by
    have q : size z ≤ 2 * size y * size (y-z) := by simpa using size_sub y (y-z)
    exact q.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.le (by norm_num)) (size_pos _).le)
  have e : C / size (y-z) ^ 5 ≤ C * (2*(size x+1))^5 / size z ^ 5 := by
    rw [div_le_div_iff₀ (pow_pos (size_pos _) _) (pow_pos (size_pos _) _)]
    simpa only [mul_pow,mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le w 5) c
  refine (mul_le_mul_of_nonneg_left ((b _ (range st t) _).trans e) (abs_nonneg _)).trans_eq ?_
  ring

private theorem convolution [CompleteSpace E] {u : ℝ → Velocity → E}
    (r : TimeRapid u) (hs : 0 < s) (st : s < T) (k : Mild K)
    (c : Continuous (fun q : ℝ × Velocity => u (clamp s T q.1) q.2)) :
    Continuous (fun q : ℝ × Velocity => ∫ z, K z • u (clamp s T q.1) (q.2-z)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨H,i,b⟩ := dominate r hs st k x.2
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun q => ?_) ?_ i (ae_of_all _ fun z => ?_)
  · exact k.meas.aestronglyMeasurable.smul ((r.space _ (hs.trans_le (range st q.1).1)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [(size_cont.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (size x.2)))] with y e
    exact ae_of_all _ (b y.1 y.2 e)
  · exact (continuous_const.smul (c.comp (show Continuous
      (fun q : ℝ × Velocity => (q.1,q.2-z)) by fun_prop))).continuousAt

theorem joint_convolution (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (k : Mild K) :
    let α := fun t => convolve K (f (max s (min t T))).val
    (∀ t, ContDiff ℝ 1 (α t)) ∧ Continuous (Function.uncurry α) ∧
    Continuous (fun q : ℝ × Velocity => fderiv ℝ (α q.1) q.2) := by
  let α := fun t => convolve K (f (clamp s T t)).val
  have r := (h.reference mom).toRegular
  have u := joint h.continuous hs T h.value
  have d : Continuous (fun q : ℝ × Velocity =>
      fderiv ℝ (f (clamp s T q.1)).val q.2) :=
    joint ((fderivCLM ℝ Velocity ℝ).continuous.comp_continuousOn h.continuous)
      hs T (fun t ht => congrArg (fderiv ℝ) (h.value t ht))
  have v : Continuous (fun q : ℝ × Velocity => fderiv ℝ (α q.1) q.2) := by
    refine (convolution r.rap₁ hs st k d).congr fun q => ?_
    have y := r.profile (hs.trans_le (range st q.1).1)
    exact (k.deriv y.rap y.diff y.rap₁ q.2).fderiv.symm
  refine ⟨fun t => contDiff_one_iff_fderiv.mpr ⟨?_,?_⟩,convolution r.rap hs st k u,v⟩
  · have y := r.profile (hs.trans_le (range st t).1)
    exact k.diff y.rap y.diff y.rap₁
  · exact v.comp (show Continuous (fun x : Velocity => (t,x)) by fun_prop)

private theorem compact_bound (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (k : Mild K) (R : ℝ) :
    let α := fun t => convolve K (f (max s (min t T))).val
    (∀ t, ContDiff ℝ 1 (α t)) ∧ Measurable (Function.uncurry α) ∧
    ∃ B : ℝ, ∀ t, ∀ x ∈ Metric.closedBall 0 R, ‖α t x‖ ≤ B ∧ ‖fderiv ℝ (α t) x‖ ≤ B := by
  obtain ⟨d,c,v⟩ := joint_convolution h mom hs st k
  have y := (isCompact_Icc (a := s) (b := T)).prod (isCompact_closedBall (0 : Velocity) R)
  obtain ⟨B,b⟩ := y.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨A,w⟩ := y.exists_bound_of_continuousOn v.continuousOn
  refine ⟨d,c.measurable,max B A,fun t x hx => ?_⟩
  have m : (max s (min t T),x) ∈ Icc s T ×ˢ Metric.closedBall 0 R := ⟨range st t,hx⟩
  have z : max s (min (max s (min t T)) T) = max s (min t T) :=
    (congrArg (max s) (min_eq_left m.1.2)).trans (max_eq_right m.1.1)
  simpa only [Function.uncurry,z] using
    And.intro ((b _ m).trans (le_max_left B A)) ((w _ m).trans (le_max_right B A))

theorem a_bound (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (i j : Axis) {R : ℝ} (_r : 0 ≤ R) :
    let α := fun (t : ℝ) (x : Velocity) => aBar γ (f (max s (min t T))).val x i j
    (∀ t, ContDiff ℝ 1 (α t)) ∧ Measurable (Function.uncurry α) ∧
    ∃ B : ℝ, ∀ t, ∀ x ∈ Metric.closedBall 0 R, ‖α t x‖ ≤ B ∧ ‖fderiv ℝ (α t) x‖ ≤ B :=
  compact_bound h mom hs st (diffusion_mild i j h.lower h.upper) R

theorem b_bound (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (i : Axis) {R : ℝ} (_r : 0 ≤ R) :
    let α := fun (t : ℝ) (x : Velocity) => bBar γ (f (max s (min t T))).val x i
    (∀ t, ContDiff ℝ 1 (α t)) ∧ Measurable (Function.uncurry α) ∧
    ∃ B : ℝ, ∀ t, ∀ x ∈ Metric.closedBall 0 R, ‖α t x‖ ≤ B ∧ ‖fderiv ℝ (α t) x‖ ≤ B :=
  compact_bound h mom hs st (drift_mild i h.lower h.upper) R

end KacLandau.Hierarchy.PhysicalBound
end
