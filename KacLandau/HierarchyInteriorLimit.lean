import KacLandau.HierarchyInteriorRate

/-! # Time regularity on every positive cylinder

At each time the finite tested values converge along the very subsequence
obtained in space-time. All ramps ending at that time have the same
limit there, so any one of them fixes the integration constant.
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
variable {y z : ℝ → ℝ}

theorem recover_interior {b : ℝ} (e : ∀ s ∈ Ioo δ T, (∫ t in s..T, y t) =
    (T-s)*b - ∫ t in s..T, (t-s)*z t) (dp : 0 < δ) (dt : δ < T)
    (i : IntervalIntegrable y volume δ T) (h : IntervalIntegrable z volume 0 T) :
    y =ᵐ[volume.restrict (Icc δ T)] version T b z := by
  have c := (version_ac b h).continuousOn
  rw [uIcc_of_le (dp.trans dt).le] at c
  have j : IntervalIntegrable (version T b z) volume δ T := (c.mono (Icc_subset_Icc_left dp.le)).intervalIntegrable_of_Icc dt.le
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc,EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [i.ae_hasDerivAt_integral,j.ae_hasDerivAt_integral] with t ht dt' u
  have it : t ∈ uIcc δ T := by rw [uIcc_of_le dt.le]; exact Ioo_subset_Icc_self u
  apply (ht it T (by simp)).unique
  refine (dt' it T (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds u.1 u.2] with s hs
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm s T (f := version T b z),
    e s hs,version_ramps b h s ⟨dp.trans hs.1,hs.2⟩]


def sampled (f : Curve) (Φ : Family) (g : Factors n) (t : ℝ) (N : ℕ) :=
  ∫ x, Compactness.scaled f Φ n N t x ∂(product g).prob

theorem interior_limit
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (le : τ ≤ T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hn : 0 < n) (g : Factors n) (m : ∀ i, Profile (g i).val)
    (dp : 0 < δ) (dt : δ < τ) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    ∃ Z b₀, PatchRate γ δ τ f a g v Z ∧ IntervalIntegrable Z volume 0 τ ∧
      productPair v g =ᵐ[volume.restrict (Icc δ τ)] version τ b₀ Z ∧
      Tendsto (fun j => sampled f (physical k B W) g τ (σ j)) atTop (𝓝 b₀) := by
  have wt := restrict_tests le w
  have bt : bounded f τ v := by
    intro l
    obtain ⟨C,y⟩ := b l
    exact ⟨C,restrict_cap le y⟩
  have ct := fun m N => restrict_cap le (cap m N)
  obtain ⟨R,p,q,S,rfl,hp,hq,ne,eq⟩ := two_hidden n
  obtain ⟨Z,j,i,e⟩ := spatial_identity.interior h info moment (dp.trans dt) le c bp bd dual
    growth wt bt ct hp hq ne eq hn g m dp dt lp lower
  obtain ⟨s,hs⟩ := exists_between dt
  let b₀ := ((∫ t in s..τ, productPair v g t) + ∫ t in s..τ, (t-s)*Z t) / (τ-s)
  refine ⟨Z,b₀,j,i,?_,?_⟩
  · obtain ⟨D,dom⟩ := patch_domination g m lp lower
    refine recover_interior ?_ dp dt
      (patch_pair_integrable (h.reference moment).toRegular bt ⟨dp,dt⟩
        (fun t ht => dom t (Ioc_subset_Icc_self ht))) i
    intro r hr
    have h' := tendsto_nhds_unique (e r hr) (e s hs)
    unfold b₀
    rw [← h',mul_div_cancel₀ _ (sub_pos.mpr hr.2).ne',add_sub_cancel_right]
  · refine (e s hs).congr' ?_
    filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop S.card)] with j hj
    exact (prefix_pair hj hn g (f τ) f k B W τ).symm


end KacLandau.Hierarchy.Bridge
end
