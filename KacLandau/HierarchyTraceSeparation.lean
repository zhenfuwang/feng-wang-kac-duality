import KacLandau.HierarchyTraceLimit

/-!
# Separation of spatial traces by the product tests of Section 4

Approximate the indicator of a closed ball in the configuration space
by products of one-particle smooth cutoffs. This uses the sup metric
on the finite product. Lebesgue differentiation then recovers a locally
integrable spatial trace without assuming pointwise continuity in space.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {n : ℕ} {u : Config n → ℝ}

theorem rapid_compact {E : Type*} [NormedAddCommGroup E] {g : Velocity → E}
    (c : Continuous g) (k : HasCompactSupport g) : Rapid g := by
  refine ⟨c,fun m => ?_⟩
  have d : Continuous (fun x => ‖g x‖ * size x ^ m) := c.norm.mul (size_cont.pow _)
  have a : HasCompactSupport (fun x => ‖g x‖ * size x ^ m) := k.norm.mul_right
  obtain ⟨B,b⟩ := a.exists_bound_of_continuous d
  refine ⟨B,(norm_nonneg _).trans (b 0),fun x => (le_div_iff₀ (pow_pos (size_pos _) _)).mpr ?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (b x))

theorem profile_compact {g : Velocity → ℝ} (d : ContDiff ℝ 2 g) (k : HasCompactSupport g) :
    Profile g := by
  have q : ContDiff ℝ 1 (fderiv ℝ g) := d.fderiv_right (by norm_num)
  exact ⟨d,rapid_compact d.continuous k,rapid_compact q.continuous (k.fderiv ℝ),
    rapid_compact (q.continuous_fderiv (by norm_num)) ((k.fderiv ℝ).fderiv ℝ)⟩

theorem normalize {c : Velocity} (b : ContDiffBump c) :
    ∃ P : PDF Velocity, Profile P.val ∧ HasCompactSupport P.val ∧
      ∃ R : ℝ, 0 < R ∧ ∀ v, b v = R * P v := by
  have i : Integrable (fun x => b x) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have p : 0 < ∫ x, b x := by
    refine (integral_pos_iff_support_of_nonneg b.nonneg' i).mpr ?_
    rw [b.support_eq]
    exact measure_ball_pos _ _ b.rOut_pos
  let z := ∫ x, b x
  let P : PDF Velocity := {
    val := fun x => b x * z⁻¹
    meas := b.continuous.measurable.mul_const _
    nonneg := fun x => mul_nonneg b.nonneg (inv_nonneg.mpr p.le)
    int := i.mul_const _
    mass := by rw [integral_mul_const]; exact mul_inv_cancel₀ p.ne' }
  have a : HasCompactSupport P.val := b.hasCompactSupport.mul_right
  refine ⟨P, profile_compact (b.contDiff.mul contDiff_const) a,a,z,p,fun v => ?_⟩
  change _ = z * (b v * z⁻¹)
  rw [mul_left_comm, mul_inv_cancel₀ (show z ≠ 0 from p.ne'),mul_one]

/-- Tests need only smooth, compactly supported one-coordinate densities. -/
def ProductZero (u : Config n → ℝ) : Prop :=
  ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    (∫ x, u x ∂(product g).prob) = 0

theorem ProductZero.cutoff (h : ProductZero u) {x : Config n}
    (b : ∀ i, ContDiffBump (x i)) :
    (∫ y : Config n, (∏ i, b i (y i)) * u y) = 0 := by
  choose g p k R _ e using fun i => normalize (b i)
  have z := h g p k
  rw [PDF.expect] at z
  simp only [e,Finset.prod_mul_distrib,mul_assoc,integral_const_mul]
  exact mul_eq_zero_of_right _ z

def shells (x : Config n) {r : ℝ} (p : 0 < r) (m : ℕ) (j : Fin n) :
    ContDiffBump (x j) :=
  ⟨r,r + 1 / ((m:ℝ)+1),p,lt_add_of_pos_right _ (by positivity)⟩

theorem ball_of_eventually (i : LocallyIntegrable u volume)
    (x : Config n) {r : ℝ} (p : 0 < r)
    (h : ∀ᶠ m in atTop, (∫ y : Config n, (∏ j, shells x p m j (y j)) * u y) = 0) :
    (∫ y in closedBall x r, u y) = 0 := by
  let b := shells x p
  let F (m : ℕ) (y : Config n) := (∏ j, b m j (y j)) * u y
  have zero (m : ℕ) (y : Config n) (q : r + 1 / ((m:ℝ)+1) < dist y x) : F m y = 0 := by
    have w : ¬ ∀ j, dist (y j) (x j) ≤ r + 1 / ((m:ℝ)+1) :=
      fun z => q.not_ge ((dist_pi_le_iff (by positivity)).mpr z)
    obtain ⟨j,hj⟩ := not_forall.mp w
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j)
      ((b m j).zero_of_le_dist (lt_of_not_ge hj).le)) _
  have l (y) : Tendsto (fun m => F m y) atTop (𝓝 ((closedBall x r).indicator u y)) := by
    by_cases e : y ∈ closedBall x r
    · rw [indicator_of_mem e]
      refine tendsto_const_nhds.congr fun m => ?_
      have d (j) : b m j (y j) = 1 :=
        (b m j).one_of_mem_closedBall ((dist_pi_le_iff p.le).mp (mem_closedBall.mp e) j)
      simp [F,d]
    rw [indicator_of_notMem e]
    have k : r < dist y x := lt_of_not_ge (mt mem_closedBall.mpr e)
    have a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r
    rw [add_zero] at a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [a.eventually (gt_mem_nhds k)] with m hm using (zero m y hm).symm
  let S := closedBall x (r+1)
  have j : Integrable (S.indicator (fun y => ‖u y‖)) :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (i.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have m (a) : AEStronglyMeasurable (F a) volume := by
    have d : Continuous (fun y : Config n => ∏ j, b a j (y j)) :=
      continuous_finsetProd _ fun j _ => (b a j).continuous.comp (continuous_apply _)
    exact d.aestronglyMeasurable.mul i.aestronglyMeasurable
  have d (a) : ∀ᵐ y, ‖F a y‖ ≤ S.indicator (fun z => ‖u z‖) y := by
    refine ae_of_all _ fun y => ?_
    by_cases e : y ∈ S
    · unfold F
      rw [indicator_of_mem e,norm_mul,Real.norm_of_nonneg
        (Finset.prod_nonneg fun j _ => (b a j).nonneg)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one
        (fun j _ => (b a j).nonneg) (fun j _ => (b a j).le_one))
    have k : r+1 < dist y x := lt_of_not_ge (mt mem_closedBall.mpr e)
    have q : 1 / ((a:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    rw [indicator_of_notMem e,zero _ _ (by linarith),norm_zero]
  have t := tendsto_integral_of_dominated_convergence _ m j d (ae_of_all _ l)
  rw [integral_indicator isClosed_closedBall.measurableSet] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr' (h.mono fun _ ha => ha.symm))

theorem ProductZero.ball (h : ProductZero u) (i : LocallyIntegrable u volume)
    (x : Config n) {r : ℝ} (p : 0 < r) :
    (∫ y in closedBall x r, u y) = 0 :=
  ball_of_eventually i x p (.of_forall fun m => h.cutoff (shells x p m))

theorem ProductZero.ae_zero (h : ProductZero u) (i : LocallyIntegrable u volume) :
    u =ᵐ[volume] 0 := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume i 1] with x hx
  have a := hx (fun _ : ℝ => x) id (l := 𝓝[>] (0:ℝ)) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [id_eq,one_mul,mem_closedBall,dist_self] using (show 0 < t from ht).le)
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [id_eq,MeasureTheory.setAverage_eq,h.ball i x (show 0 < t from ht),smul_zero,Pi.zero_apply]

end KacLandau.Hierarchy.Trace
end
