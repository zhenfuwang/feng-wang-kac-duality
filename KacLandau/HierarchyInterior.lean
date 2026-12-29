import KacLandau.HierarchyInteriorLimit

/-! # A single absolutely continuous version for every localized product

The fixed-time limits on overlapping cylinders agree by uniqueness of
continuous representatives. The value at the left endpoint is immaterial.
-/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}

open Trace

def Interior (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (Φ : Family)
    (σ : ℕ → ℕ) (n : ℕ) :=
  ∀ (g : Factors n), (∀ i, Profile (g i).val) → ∀ {δ τ L : ℝ}, 0 < δ → δ < τ → τ ≤ T →
    0 < L → (∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) →
    ∃ Y Z, PatchRate γ δ τ f a g v Z ∧
      productPair v g =ᵐ[volume.restrict (Icc δ τ)] Y ∧
      AbsolutelyContinuousOnInterval Y δ τ ∧
      (∀ᵐ t ∂volume.restrict (Icc δ τ), HasDerivAt Y (Z t) t) ∧
      ∀ t ∈ Ioc δ τ, Tendsto (fun j => sampled f Φ g t (σ j)) atTop (𝓝 (Y t))

theorem regular_products
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0))
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hn : 0 < n) : Interior γ T f a v (physical k B W) σ n := by
  intro g m δ τ L dp dt le lp lower
  obtain ⟨Z,r,j,i,hv,_⟩ := interior_limit h info moment le c bp bd dual growth w b cap
    hn g m dp dt lp lower
  have sub : Icc δ τ ⊆ uIcc 0 τ := by
    rw [uIcc_of_le (dp.trans dt).le]
    exact Icc_subset_Icc_left dp.le
  have ac := version_ac r i
  refine ⟨version τ r Z,Z,j,hv,ac.mono (by rwa [uIcc_of_le dt.le]),?_,?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact (version_deriv _ i).mono fun _ ht it => ht (sub it)
  intro t ht
  have st : Icc δ t ⊆ Icc δ τ := Icc_subset_Icc_right ht.2
  obtain ⟨Z',r',_,i',hv',l⟩ := interior_limit h info moment (ht.2.trans le)
    c bp bd dual growth w b cap hn g m dp ht.1 lp (fun s hs => lower s (st hs))
  have c₁ := ac.continuousOn.mono (st.trans sub)
  have c₂ := (version_ac r' i').continuousOn
  rw [uIcc_of_le (dp.trans ht.1).le] at c₂
  have em := (hv.filter_mono (ae_mono (Measure.restrict_mono_set _ st))).symm.trans hv'
  have e := Measure.eqOn_of_ae_eq em c₁ (c₂.mono (Icc_subset_Icc_left dp.le))
    (by rw [interior_Icc,closure_Ioo ht.1.ne])
  rw [e (right_mem_Icc.mpr ht.1.le),version_end]
  exact l


end KacLandau.Hierarchy.Bridge
end
