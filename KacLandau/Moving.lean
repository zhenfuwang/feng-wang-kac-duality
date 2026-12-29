import KacLandau.Evolution

/-! # Time-dependent tests for the backward evolution -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasureSpace X]

def L1ContinuousOn (p : ℝ → X → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Tendsto (fun s => lOne (p s - p t)) (𝓝[I] t) (𝓝 0)

def L1DerivAt (p : ℝ → X → ℝ) (a : X → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun s => lOne ((s-t)⁻¹ • (p s - p t) - a)) (𝓝[≠] t) (𝓝 0)

namespace Scheme
variable {S : Scheme X} {p : ℝ → X → ℝ} {a d : X → ℝ} {t T : ℝ}

theorem Dense.joint (h : S.Dense) {ι : Type*} {l : Filter ι} {b : ι → X → ℝ}
    {r : ι → ℝ} (w : Test X) (ha : Integrable a) (hi : ∀ᶠ i in l, Integrable (b i))
    (hr : Tendsto r l (𝓝[Ici 0] t)) (ht : 0 ≤ t)
    (hc : Tendsto (fun i => lOne (b i - a)) l (𝓝 0)) :
    Tendsto (fun i => S.value (b i) w (r i)) l (𝓝 (S.value a w t)) := by
  have k := (h.cont ha w t ht).tendsto.comp hr
  rw [Metric.tendsto_nhds] at k ⊢
  intro ε he
  filter_upwards [hi,k _ (half_pos he),hc.eventually (gt_mem_nhds (half_pos he))] with i h1 h2 h3
  rw [Function.comp_apply,Real.dist_eq] at h2
  rw [Real.dist_eq]
  exact (abs_sub_le _ (S.value a w (r i)) _).trans_lt
    ((add_lt_add ((S.diff h1 ha w _).trans_lt h3) h2).trans_eq (add_halves _))

def backward (S : Scheme X) (T : ℝ) (p : ℝ → X → ℝ) (w : Test X) (t : ℝ) :=
  S.value (p t) w (T-t)

theorem Dense.backward_cont (h : S.Dense) (w : Test X) (hi : ∀ t, Integrable (p t))
    (hc : L1ContinuousOn p (Icc 0 T)) :
    ContinuousOn (S.backward T p w) (Icc 0 T) := by
  intro t ht
  exact h.joint (b := p) (r := fun s => T-s) w (hi t) (.of_forall hi)
    (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt,
        (eventually_mem_nhdsWithin).mono fun _ hs => sub_nonneg.mpr hs.2⟩)
    (sub_nonneg.mpr ht.2) (hc t ht)

theorem Dense.backward_deriv (h : S.Dense) (w : Test X) (hi : ∀ s, Integrable (p s))
    (ht : t < T) (ha : Integrable a) (hp : L1DerivAt p a t) (v : S.Valid (p t) d) :
    HasDerivAt (S.backward T p w) (S.value (a-d) w (T-t)) t := by
  have hr : Tendsto (fun s => T-s) (𝓝[≠] t) (𝓝[Ici 0] (T-t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt,
        (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds |>.mono
          fun _ hs => sub_nonneg.mpr hs.le⟩
  have z := h.joint (b := fun s => (s-t)⁻¹ • (p s - p t)) w ha
    (.of_forall fun s => ((hi s).sub (hi t)).smul _) hr (sub_nonneg.mpr ht.le) hp
  have y := (h.deriv v w (sub_pos.mpr ht)).comp t ((hasDerivAt_id' t).const_sub T)
  rw [S.sub ha v.int',hasDerivAt_iff_tendsto_slope]
  rw [hasDerivAt_iff_tendsto_slope] at y
  have a' := z.add y
  rw [mul_neg_one,← sub_eq_add_neg] at a'
  refine a'.congr fun s => ?_
  simp only [slope_def_field,backward,Function.comp_apply,
    S.smul ((hi s).sub (hi t)),S.sub (hi s) (hi t)]
  ring

end Scheme
end KacLandau
end
