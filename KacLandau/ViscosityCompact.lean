import KacLandau.Viscosity

/-!
# Compactness without loss of mass in Appendix A

We take simultaneous weak L² limits at every time. For each fixed energy
cutoff the pair terms vanish identically. The remaining Laplacian is
multiplied by ε and its integral tends to zero uniformly on the time slab.
This recovers the total mass of the limit without assuming tightness.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace KacLandau.Barrier
variable {κ : ℕ → ℕ} {n : ℕ} {T γ M : ℝ} {χ : ℝ → ℝ}
  {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)}

theorem mass_at_most_one (p : ℕ → PDF (Config n)) {u : Config n → ℝ}
    (m : Measurable u) (b : ∀ x, u x ∈ Icc 0 M)
    (l : ∀ g : Config n → ℝ, MemLp g 2 →
      Tendsto (fun i => ∫ x, p i x * g x) subnet (𝓝 (∫ x, u x * g x))) :
    Integrable u := by
  let D := shells n
  have i (k) : IntegrableOn u (D.sets k) :=
    IntegrableOn.of_bound (D.finite k) m.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (b x).1]; exact (b x).2)
  have e (k) : (∫ x in D.sets k, u x) ≤ 1 := by
    have z := D.local_lim l (measurable_const (a := (1:ℝ))) k (C := 1) (by simp)
    simp only [mul_one] at z
    exact le_of_tendsto' z fun a => (setIntegral_le_integral (p a).int
      (ae_of_all _ (p a).nonneg)).trans_eq (p a).mass
  refine ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => (b x).1)).mpr ?_⟩
  let ν := (volume : Measure (Config n)).withDensity (fun x => ENNReal.ofReal (u x))
  have a : (∫⁻ x, ENNReal.ofReal (u x)) = ν univ := by
    rw [show ν univ = _ from withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [a, ← D.cover, D.mono.measure_iUnion]
  refine lt_of_le_of_lt (iSup_le (a := ENNReal.ofReal 1) fun k => ?_) ENNReal.ofReal_lt_top
  rw [show ν (D.sets k) = _ from withDensity_apply _ (D.meas k),
    ← ofReal_integral_eq_lintegral_ofReal (i k) (ae_of_all _ fun x => (b x).1)]
  exact ENNReal.ofReal_le_ofReal (e k)

variable {r : ℕ → ℝ}

def Viscous (γ : ℝ) (χ : ℝ → ℝ) (T : ℝ) (P : ℕ → PDF (Config n))
    (F : ℕ → ℝ → PDF (Config n)) (r : ℕ → ℝ) : Prop :=
  ∀ m, IntegratedWeak (regularized γ (r m) χ n) T (P m) (F m)

def Along (γ : ℝ) (χ : ℝ → ℝ) (T : ℝ) (P : ℕ → PDF (Config n))
    (F : ℕ → ℝ → PDF (Config n)) (κ : ℕ → ℕ) : Prop :=
  ∀ m, IntegratedWeak (regularized γ (radius (κ m)) χ n) T (P m) (F m)

abbrev Approximation (γ : ℝ) (χ : ℝ → ℝ) (T : ℝ) (P : ℕ → PDF (Config n))
    (F : ℕ → ℝ → PDF (Config n)) := Along γ χ T P F id

theorem Viscous.radial (h : Viscous γ χ T P F r) (hk : Sizes r)
    (initial : WeakTests P atTop P₀) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    Tendsto (fun m => ∫ x, cutoff k x ∂(F m t).prob) atTop
      (𝓝 (∫ x, cutoff k x ∂P₀.prob)) := by
  have d : ContDiff ℝ ∞ (cutoff k : Config n → ℝ) :=
    ((shellBump 0).contDiff.comp energy_smooth).comp
      (show ContDiff ℝ ∞ (fun x : Config n => radius k • x) by fun_prop)
  obtain ⟨C,c⟩ := (laplacian_compact (cutoff_compact (n := n) k)).exists_bound_of_continuous
    (laplacian_cont (cutoff_smooth k))
  have bound (m : ℕ) :
      ‖(∫ x, cutoff k x ∂(F m t).prob) - ∫ x, cutoff k x ∂(P m).prob‖ ≤
        r m * C * volume.real (Ioc 0 t) := by
    rw [((h m).equation _ (cutoff_smooth k) (cutoff_compact k)).2 t ht, add_sub_cancel_left]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s _ => ?_
    refine (norm_integral_le_of_norm_le_const (C := r m * C) ?_).trans_eq (by simp)
    exact ae_of_all _ fun x => by
      rw [regularized_cutoff, norm_mul, Real.norm_of_nonneg (hk.range m).1.le]
      exact mul_le_mul_of_nonneg_left ((congrArg norm
        (laplacian_rescale (shellCut_smooth 0) (radius k) x)).symm.le.trans (c x)) (hk.range m).1.le
  have b := squeeze_zero (fun m => norm_nonneg _) bound
    (by simpa only [zero_mul,Function.comp_def] using (hk.small.mul_const C).mul_const (volume.real (Ioc 0 t)))
  have v := tendsto_iff_norm_sub_tendsto_zero.mpr
    (show Tendsto (fun m => ‖((∫ x, cutoff k x ∂(F m t).prob) -
      ∫ x, cutoff k x ∂(P m).prob) - 0‖) atTop (𝓝 0) by simpa only [sub_zero] using b)
  simpa only [zero_add,sub_add_cancel] using v.add (initial _ d (cutoff_compact k))

/-- The same filter works simultaneously for all times and spatial tests.
The resulting probability density is bounded by the original cap. -/
theorem Viscous.compact (h : Viscous γ χ T P F r) (hk : Sizes r)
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
  have eq (k : ℕ) : (∫ x, cutoff k x * u x) = ∫ x, cutoff k x * P₀ x := by
    have z := l (cutoff k) ((cutoff_smooth k).continuous.memLp_of_hasCompactSupport
      (cutoff_compact k))
    have v := (h.radial hk initial ht k).mono_left subnet_le
    simp only [PDF.expect] at v
    simp_rw [mul_comm (cutoff k _)]
    exact tendsto_nhds_unique z v
  have mass : (∫ x, u x) = 1 :=
    (tendsto_nhds_unique (mass_cutoff i) ((mass_cutoff P₀.int).congr fun k => (eq k).symm)).trans
      P₀.mass
  let q : PDF (Config n) := ⟨u,m,fun x => (b x).1,i,mass⟩
  refine ⟨q,fun _ => ⟨fun x => (b x).2,fun φ d k => ?_⟩⟩
  simp only [PDF.expect]
  exact l _ (d.continuous.memLp_of_hasCompactSupport k)

theorem Along.radial (h : Along γ χ T P F κ) (hk : Tendsto κ atTop atTop)
    (initial : WeakTests P atTop P₀) {t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    Tendsto (fun m => ∫ x, cutoff k x ∂(F m t).prob) atTop
      (𝓝 (∫ x, cutoff k x ∂P₀.prob)) :=
  Viscous.radial (r := radius ∘ κ) h (radius_sizes.select hk) initial ht k

theorem Along.compact (h : Along γ χ T P F κ) (hk : Tendsto κ atTop atTop)
    (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M) :
    ∃ G : ℝ → PDF (Config n), ∀ t ∈ Icc 0 T,
      (∀ x, G t x ≤ M) ∧ WeakTests (fun m => F m t) subnet (G t) :=
  Viscous.compact (r := radius ∘ κ) h (radius_sizes.select hk) initial hc cap

end KacLandau.Barrier
end
