import KacLandau.Variance

/-! # The L¹ law of large numbers for a single observable -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {g : X → ℝ} {n : ℕ}

omit [MeasurableSpace X] in
theorem empirical_sub (f g : X → ℝ) (x : Fin n → X) :
    empirical (fun y => f y - g y) x = empirical f x - empirical g x := by
  simp only [empirical,sum_sub_distrib,sub_div]

omit [MeasurableSpace X] in
theorem empirical_const (a : ℝ) (hn : 0 < n) (x : Fin n → X) :
    empirical (fun _ => a) x = a := by simp [empirical,hn.ne']

omit [MeasurableSpace X] in
theorem empirical_le (f : X → ℝ) (x : Fin n → X) :
    |empirical f x| ≤ empirical (fun y => |f y|) x := by
  rw [empirical,empirical,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem empirical_L1_of_sq (hg : Integrable g μ) (hs : Integrable (fun x => g x ^ 2) μ) :
    Tendsto (fun n => ∫ x, |empirical g x - ∫ y, g y ∂μ| ∂law n μ) atTop (𝓝 0) := by
  let m := ∫ y, g y ∂μ
  have i : Integrable (fun x => g x - m) μ := hg.sub (integrable_const _)
  have s : Integrable (fun x => (g x - m)^2) μ := by
    have b (x : X) : (g x - m)^2 = g x ^ 2 - 2*m*g x + m^2 := by ring
    simp_rw [b]
    exact (hs.sub (hg.const_mul _)).add (integrable_const _)
  have z : ∫ y, g y - m ∂μ = 0 := by rw [integral_sub hg (integrable_const _)]; simp [m]
  refine (empirical_abs_lim i s z).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [empirical_sub,empirical_const _ hn,m]

theorem empirical_L1 (hg : Integrable g μ) :
    Tendsto (fun n => ∫ x, |empirical g x - ∫ y, g y ∂μ| ∂law n μ) atTop (𝓝 0) := by
  let u := fun (m : ℕ) (x : X) => if |g x| ≤ m then g x else 0
  have m' (m : ℕ) : MeasurableSet {x | |hg.aestronglyMeasurable.mk g x| ≤ m} := by
    simp_rw [← Real.norm_eq_abs]
    exact measurableSet_le hg.aestronglyMeasurable.measurable_mk.norm measurable_const
  have ui (m) : Integrable (u m) μ := by
    apply (hg.indicator (m' m)).congr
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk] with x hx
    simp only [u,Set.indicator, Set.mem_ofPred_eq,← hx]
  have us (m) : Integrable (fun x => (u m x)^2) μ := by
    have ub (x) : ‖u m x‖ ≤ (m:ℝ) := by
      unfold u
      split
      · rw [Real.norm_eq_abs]; assumption
      · rw [norm_zero]; positivity
    simpa only [sq] using (ui m).mul_bdd (ui m).aestronglyMeasurable (ae_of_all μ ub)
  let r := fun m x => g x - u m x
  have ri (m) : Integrable (r m) μ := hg.sub (ui m)
  have lim : Tendsto (fun m => ∫ x, |r m x| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence _ (fun m => (ri m).abs.aestronglyMeasurable)
      hg.abs (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · unfold r u
      split <;> simp [Real.norm_eq_abs]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |g x|)] with m h
      simp [r,u,h]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun _ => abs_nonneg _), fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  filter_upwards [(empirical_L1_of_sq (ui m) (us m)).eventually (gt_mem_nhds (half_pos he)),
    eventually_gt_atTop 0] with n hn n₀
  let D := ∫ y, |r m y| ∂μ
  have d : |(∫ y, g y ∂μ) - ∫ y, u m y ∂μ| ≤ D := by
    rw [← integral_sub hg (ui m)]
    exact abs_integral_le_integral_abs
  let v := fun x : Fin n → X => |empirical (u m) x - ∫ y, u m y ∂μ|
  let a := fun x : Fin n → X => empirical (fun y => |r m y|) x
  have vi : Integrable v (law n μ) := ((empirical_int (ui m) n).sub' (integrable_const _)).abs
  have ai : Integrable a (law n μ) := empirical_int (ri m).abs n
  have b (x : Fin n → X) :
      |empirical g x - ∫ y, g y ∂μ| ≤ v x + a x + D := by
    have z := empirical_le (r m) x
    change |empirical (fun y => g y - u m y) x| ≤ a x at z
    rw [empirical_sub] at z
    dsimp only [v]
    rw [abs_le] at z d ⊢
    constructor <;> linarith [le_abs_self (empirical (u m) x - ∫ y, u m y ∂μ),
      neg_le_abs (empirical (u m) x - ∫ y, u m y ∂μ)]
  have q := integral_mono ((empirical_int hg n).sub' (integrable_const (∫ y, g y ∂μ))).abs
    ((vi.add ai).add (integrable_const D)) b
  rw [integral_add' (vi.add ai) (integrable_const _), integral_add' vi ai,
    integral_const,probReal_univ,one_smul] at q
  have h₁ : ∫ x, v x ∂law n μ < ε/2 := hn
  have h₂ : ∫ x, a x ∂law n μ = D := integral_empirical (ri m).abs n₀
  change D < ε/4 at hm
  exact q.trans_lt (by linarith)

end KacLandau
end
