import KacLandau.JointRecoveryGenerator

/-! # Compactness for a sequence of varying collision frequencies -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}


def Flow (γ T : ℝ) (P : ℕ → PDF (Config n))
    (F : ℕ → ℝ → PDF (Config n)) (r : ℕ → ℝ) : Prop :=
  ∀ m, IntegratedWeak (operator γ (r m) n) T (P m) (F m)

theorem Flow.radial (h : Flow γ T P F r) (hk : Sizes r)
    (initial : WeakTests P atTop P₀) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    Tendsto (fun m => ∫ x, Barrier.cutoff k x ∂(F m t).prob) atTop
      (𝓝 (∫ x, Barrier.cutoff k x ∂P₀.prob)) := by
  have d : ContDiff ℝ ∞ (Barrier.cutoff k : Config n → ℝ) :=
    ((shellBump 0).contDiff.comp energy_smooth).comp
      (show ContDiff ℝ ∞ (fun x : Config n => radius k • x) by fun_prop)
  obtain ⟨C,c⟩ := (laplacian_compact (cutoff_compact (n := n) k)).exists_bound_of_continuous
    (laplacian_cont (cutoff_smooth k))
  have bound (m : ℕ) :
      ‖(∫ x, Barrier.cutoff k x ∂(F m t).prob) - ∫ x, Barrier.cutoff k x ∂(P m).prob‖ ≤
        r m * C * volume.real (Ioc 0 t) := by
    rw [((h m).equation _ (cutoff_smooth k) (cutoff_compact k)).2 t ht, add_sub_cancel_left]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s _ => ?_
    refine (norm_integral_le_of_norm_le_const (C := r m * C) ?_).trans_eq (by simp)
    exact ae_of_all _ fun x => by
      rw [operator,regularized_cutoff, norm_mul, Real.norm_of_nonneg (hk.range m).1.le]
      exact mul_le_mul_of_nonneg_left ((congrArg norm
        (laplacian_rescale (shellCut_smooth 0) (radius k) x)).symm.le.trans (c x)) (hk.range m).1.le
  have b := squeeze_zero (fun m => norm_nonneg _) bound
    (by simpa only [zero_mul,Function.comp_def] using (hk.small.mul_const C).mul_const (volume.real (Ioc 0 t)))
  have v := tendsto_iff_norm_sub_tendsto_zero.mpr
    (show Tendsto (fun m => ‖((∫ x, Barrier.cutoff k x ∂(F m t).prob) -
      ∫ x, Barrier.cutoff k x ∂(P m).prob) - 0‖) atTop (𝓝 0) by simpa only [sub_zero] using b)
  simpa only [zero_add,sub_add_cancel] using v.add (initial _ d (cutoff_compact k))

/-- The same filter works simultaneously for all times and spatial tests.
The resulting probability density is bounded by the original cap. -/
theorem Flow.compact (h : Flow γ T P F r) (hk : Sizes r)
    (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M) :
    ∃ G : ℝ → PDF (Config n), ∀ t ∈ Icc 0 T,
      (∀ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t) := by
  suffices ∀ t : ℝ, ∃ q : PDF (Config n), t ∈ Icc 0 T →
      (∀ x, q x ≤ M) ∧ WeakTests (fun m => F m t) subnet q from Classical.axiomOfChoice this
  intro t
  by_cases ht : t ∈ Icc 0 T
  swap
  · exact ⟨P₀,fun e => (ht e).elim⟩
  obtain ⟨u,m,_,b,l⟩ := PDF.weak_bounded (fun j => F j t) hc.le (fun j => cap j t ht)
  have i := mass_at_most_one _ m b l
  have eq (k : ℕ) : (∫ x, Barrier.cutoff k x * u x) = ∫ x, Barrier.cutoff k x * P₀ x := by
    have z := l (Barrier.cutoff k) ((cutoff_smooth k).continuous.memLp_of_hasCompactSupport
      (cutoff_compact k))
    have v := (h.radial hk initial ht k).mono_left subnet_le
    simp only [PDF.expect] at v
    simp_rw [mul_comm (Barrier.cutoff k _)]
    exact tendsto_nhds_unique z v
  have mass : (∫ x, u x) = 1 :=
    (tendsto_nhds_unique (mass_cutoff i) ((mass_cutoff P₀.int).congr fun k => (eq k).symm)).trans
      P₀.mass
  let q : PDF (Config n) := ⟨u,m,fun x => (b x).1,i,mass⟩
  refine ⟨q,fun _ => ⟨fun x => (b x).2,fun φ d k => ?_⟩⟩
  simp only [PDF.expect]
  exact l _ (d.continuous.memLp_of_hasCompactSupport k)


end KacLandau.JointFisher.Recovery
end
