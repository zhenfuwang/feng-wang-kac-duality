import KacLandau.WienerContinuity

/-! # Brownian motion and the independent Kac channels -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace KacLandau.Wiener

private theorem nearby {s t : ℝ≥0} {n : ℕ} (a : s ≤ t) (b : dist s t < (1/32:ℝ)^n) :
    idx n s ≤ idx n t ∧ idx n t - idx n s ≤ 1 := by
  have y : (s:ℝ) ≤ t := a
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right y (by positivity)),?_⟩
  rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr y),one_div,inv_pow,
    ← one_div,lt_div_iff₀ (by positivity)] at b
  have z : (idx n t:ℝ) < (idx n s:ℝ) + 2 := by
    unfold idx
    linarith [Nat.floor_le (by positivity : 0 ≤ (t:ℝ)*32^n),Nat.lt_floor_add_one ((s:ℝ)*32^n)]
  have : idx n t < idx n s + 2 := by exact_mod_cast z
  omega

theorem continuous_version : ∀ᵐ x ∂law, Continuous (fun t => version t x) := by
  filter_upwards [ae_all_iff.mpr good] with x hx
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨T,hT⟩ := exists_nat_gt ((t:ℝ)+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx T)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have z : Tendsto (fun n : ℕ => 65 * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 65
  obtain ⟨n,hn,en⟩ := ((eventually_ge_atTop N).and (z.eventually (gt_mem_nhds hε))).exists
  refine ⟨(1/32:ℝ)^n,by positivity,?_⟩
  intro s hs
  have st : (s:ℝ) ≤ T := by
    have u := hs.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    rw [NNReal.dist_eq] at u
    linarith [(abs_lt.mp u).2]
  have tt : (t:ℝ) ≤ T := by linarith
  have e (a b : ℝ≥0) (ab : a ≤ b) (hb : (b:ℝ) ≤ T) (r : dist a b < (1/32:ℝ)^n) :
      dist (sample x n a) (sample x n b) ≤ (1/2:ℝ)^n := by
    obtain ⟨i,j⟩ := nearby ab r
    exact (chain (x := x) (T := T) hN hn i (idx_le hb n)).trans
      (mul_le_of_le_one_left (by positivity) (by exact_mod_cast j))
  have v : dist (sample x n s) (sample x n t) ≤ (1/2:ℝ)^n := by
    rcases le_total s t with a|a
    · exact e s t a tt hs
    rw [dist_comm]
    exact e t s a st ((dist_comm t s).trans_lt hs)
  refine lt_of_le_of_lt (dist_triangle4 _ (sample x n s) (sample x n t) _) ?_
  rw [dist_comm (version s x)]
  linarith [bound (x := x) hN st hn,bound (x := x) hN tt hn]

theorem brownian : IsBrownianReal version law :=
  ⟨pre_brownian.congr sampled,continuous_version⟩

/-- Each coordinate function is measurable for the original cylinder
σ-algebra, without completing the probability space. -/
theorem measurable_version (t : ℝ≥0) : Measurable (version t) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n x => sample x n t)
    (fun n => (measurable_pi_apply (tick n (idx n t))).stronglyMeasurable)).measurable

open KacLandau.SDE

/-- Independence as random paths equipped with the product σ-algebra. -/
theorem paths (n : ℕ) :
    iIndepFun (fun c (ω : Samples n Path) t => driver version c t ω) (productLaw n law) :=
  independent_paths measurable_version n law


theorem channels (n : ℕ) (I : Channel n → Finset ℝ≥0) :
    (∀ c : Channel n, IsBrownianReal (driver version c) (productLaw n law)) ∧
    iIndepFun (fun c (ω : Samples n Path) => (I c).restrict (fun t => driver version c t ω))
      (productLaw n law) ∧
    ∀ (i j : Fin n) (a : Axis), i ≠ j → IsBrownianReal (Z version i j a) (productLaw n law) :=
  ⟨driver_brownian brownian,independent_grids brownian I,fun _ _ a d => Z_brownian brownian a d⟩

end KacLandau.Wiener
end
