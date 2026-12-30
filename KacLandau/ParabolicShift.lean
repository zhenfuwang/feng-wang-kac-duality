import KacLandau.ParabolicWalk

/-! # An integrable envelope for every centered translation on a compact test -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
variable {n : ℕ} {ε : ℝ} {χ : ℝ → ℝ} (γ : ℝ) (p : 0 < ε) (cut : Truncation χ)

variable {φ : Config n → ℝ}

theorem line_sample (d : ContDiff ℝ 2 φ) (x u : Config n) (m : ℕ) :
    ∃ t, |t| < radius m ∧ centered (fun s : ℝ => φ (x + s • u)) (radius m) =
      fderiv ℝ (fderiv ℝ φ) (x + t • u) u u := by
  let a (s : ℝ) := fderiv ℝ φ (x + s • u) u
  let b (s : ℝ) := fderiv ℝ (fderiv ℝ φ) (x + s • u) u u
  have k (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • u) u s := by
    simpa using ((hasDerivAt_id' s).smul_const u).const_add x
  have f (s : ℝ) : HasDerivAt (fun t : ℝ => φ (x + t • u)) (a s) s :=
    (d.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)
  have h := d.fderiv_right (m := 1) (by norm_num)
  have g (s : ℝ) : HasDerivAt a (b s) s := by
    have z := ((h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)).clm_apply
      (hasDerivAt_const s u)
    simpa [a,b,Function.comp_def] using z
  exact centered_exists f g (radius_pos m)

theorem heat_dom (d : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (u : Config n) :
    ∃ B : Config n → ℝ, Integrable B ∧ ∀ x m,
      |centered (fun s : ℝ => φ (x + s • u)) (radius m)| ≤ B x := by
  let g (x : Config n) := fderiv ℝ (fderiv ℝ φ) x u u
  have cm := (d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  have c : Continuous g := (cm.clm_apply continuous_const).clm_apply continuous_const
  have h : HasCompactSupport g := ((k.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : Config n →L[ℝ] Config n →L[ℝ] ℝ => A u u) (by simp)
  obtain ⟨C,b⟩ := h.exists_bound_of_continuous c
  obtain ⟨R,r⟩ := h.isCompact.isBounded.subset_closedBall 0
  let S := Metric.closedBall (0 : Config n) (R + ‖u‖)
  refine ⟨S.indicator (fun _ => C), (integrable_indicator_iff
    Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne),fun x m => ?_⟩
  obtain ⟨t,ht,e⟩ := line_sample d x u m
  rw [e]
  change |g (x + t • u)| ≤ _
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx,← Real.norm_eq_abs]
    exact b _
  rw [Set.indicator_of_notMem hx]
  suffices g (x + t • u) = 0 by simp [this]
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  apply hx
  have z := r hz
  rw [Metric.mem_closedBall,dist_zero_right] at z
  unfold S
  rw [Metric.mem_closedBall,dist_zero_right]
  have j : ‖t • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht.le.trans (radius_sizes.range m).2)
  exact (show ‖x‖ ≤ ‖x + t • u‖ + ‖t • u‖ by
    simpa using norm_sub_le (x + t • u) (t • u)).trans (add_le_add z j)

end KacLandau.Barrier.ViscousWalk
end
