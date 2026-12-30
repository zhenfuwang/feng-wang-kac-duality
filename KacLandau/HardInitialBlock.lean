import KacLandau.HardInitialRay

/-! # A uniform inner trace bound near a point of unit relative speed -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Hard

open Module

private theorem positive_block {W : Config 2 → ℝ} (d : Continuous W)
    {y : Config 2} (sy : s y = 1) (wy : 0 < W y) :
    ∃ (K : Set (Config 2)) (a b m δ : ℝ), IsCompact K ∧ 0 < volume.real K ∧
      0 < a ∧ a < b ∧ 0 < m ∧ 0 < δ ∧ ∀ x ∈ K, a^2*s x ≤ 1 - 2*δ ∧
        1 ≤ b^2*s x ∧ ∀ t ∈ Icc a b, m ≤ W (t • x) := by
  let m := W y / 2
  have u : 0 < m := half_pos wy
  have e : {q : Config 2 × ℝ | m ≤ W (q.2 • q.1)} ∈ 𝓝 (y,1) := by
    have c : Continuous (fun q : Config 2 × ℝ => W (q.2 • q.1)) :=
      d.comp (continuous_snd.smul continuous_fst)
    exact (c.continuousAt (x := (y,1))).preimage_mem_nhds
      (Ici_mem_nhds (show m < W ((1:ℝ) • y) by rw [one_smul]; exact half_lt_self wy))
  obtain ⟨U,j,V,k,w⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨a,b,_,f,g⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem k (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨ha,hb⟩ := Icc_mem_nhds_iff.mp f
  have h := ha.trans hb
  have p : 0 < a := (g (left_mem_Icc.mpr h.le)).2
  have r : a^2 < 1 := by nlinarith
  let δ := (1-a^2)/4
  have t : 0 < δ := by unfold δ; linarith
  have i : {x | a^2*s x ≤ 1 - 2*δ} ∈ 𝓝 y := by
    have c : Continuous (fun x => a^2*s x) := continuous_const.mul s_smooth.continuous
    exact (c.continuousAt (x := y)).preimage_mem_nhds
      (Iic_mem_nhds (show a^2*s y < 1 - 2*δ by rw [sy]; unfold δ; linarith))
  have l : {x | 1 ≤ b^2*s x} ∈ 𝓝 y := by
    have c : Continuous (fun x => b^2*s x) := continuous_const.mul s_smooth.continuous
    exact (c.continuousAt (x := y)).preimage_mem_nhds
      (Ici_mem_nhds (show 1 < b^2*s y by rw [sy]; nlinarith))
  obtain ⟨ρ,o,bound⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem j (inter_mem i l))
  have aK := isCompact_closedBall y ρ
  refine ⟨_,a,b,m,δ,aK,?_,p,h,u,t,fun x hx => ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume y o).ne'
      aK.measure_lt_top.ne
  obtain ⟨hx₁,hx₂,hx₃⟩ := bound hx
  exact ⟨hx₂,hx₃,fun v hv => @w (x,v) ⟨hx₁,(g hv).1⟩⟩

private theorem ray_product_nonneg {W : Config 2 → ℝ}
    (n : ∀ x, 1/2 ≤ s x → 0 ≤ W x) {h : ℝ} (p : 0 < h) (q : h < 1/4)
    (x : Config 2) : 0 ≤ W x * innerRamp h (s x) := by
  by_cases b : 1/2 ≤ s x
  · exact mul_nonneg (n x b) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg (profile_deriv_nonneg _) p.le))
  have y := (div_lt_iff₀ p).mpr (show s x-1 < (-2)*h by linarith)
  simp [innerRamp,profile_deriv_lt (show (s x - 1)/h + 3 < 1 by linarith)]

/-- For continuous weights this only needs a positive value at one point of
the sphere and nonnegativity of the weight on the nearby inner strip. -/
theorem inner_trace {W : Config 2 → ℝ} (d : Continuous W) (k : HasCompactSupport W)
    (n : ∀ x, 1/2 ≤ s x → 0 ≤ W x) {y : Config 2} (sy : s y = 1) (wy : 0 < W y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), c ≤ ∫ x, W x * innerRamp h (s x) := by
  obtain ⟨K,a,b,m,δ,f,g,p,q,u,v,i⟩ := positive_block d sy wy
  refine ⟨volume.real K * (m*a) / ((b-a) * (a ^ finrank ℝ (Config 2))⁻¹),?_,?_⟩
  · have := sub_pos.mpr q
    positivity
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds v),
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with h ph yh zh
  refine ray_comparison f p q (d.mul ((inner_smooth h).continuous.comp s_smooth.continuous))
    k.mul_right (ray_product_nonneg n ph zh) ?_
  intro x hx
  obtain ⟨j,l,w⟩ := i x hx
  exact ray_lower p q u ph d (by linarith) l w

end KacLandau.Hard
end
