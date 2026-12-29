import KacLandau.HierarchyPatchWeak

/-! # Local products separate traces on the positive part of a tensor law

Use a fixed density threshold first. A countable family of thresholds
then covers the positive set without a common time interval or a global
lower bound for the reference density.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Duality Compactness Trace

variable {T γ M B A L : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}
    {u : Config n → ℝ}

theorem patch_separation (p : 0 < T) (h : Regular f a)
    (i : LocallyIntegrable u volume)
    (test : ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
      ∀ {δ : ℝ}, 0 < δ → δ < T →
      (∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) →
      (∫ x, u x ∂(product g).prob) = 0) :
    ∀ᵐ x, L < (f T).tensor n x → u x = 0 := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume i 1] with x hx px
  have a' := hx (fun _ : ℝ => x) id (l := 𝓝[>] (0:ℝ)) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [id_eq,one_mul,mem_closedBall,dist_self] using (show 0 < t from ht).le)
  obtain ⟨U,hu,V,hv,m⟩ := mem_nhds_prod_iff.mp
    ((tensor_joint h p x).preimage_mem_nhds (lt_mem_nhds px))
  obtain ⟨ε,ep,ue⟩ := nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨ρ,hρ,ve⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let δ := max (T/2) (T-ε)
  have dp : 0 < δ := (half_pos p).trans_le (le_max_left _ _)
  have dt : δ < T := max_lt (half_lt_self p) (by linarith)
  have lower (t) (ht : t ∈ Icc δ T) (y) (hy : dist y x ≤ ρ) :
      L ≤ (f t).tensor n y := by
    have it : dist t T ≤ ε := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [(le_max_right (T/2) (T-ε)).trans ht.1]
    exact le_of_lt (m (show (t,y) ∈ U ×ˢ V from ⟨ue it,ve hy⟩))
  refine tendsto_nhds_unique a' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with s sp hs
  have pos : 0 < s := sp
  have z : (∫ y in closedBall x s, u y) = 0 := by
    refine ball_of_eventually i x pos ?_
    have j := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
    rw [add_zero] at j
    filter_upwards [j.eventually (gt_mem_nhds (show s < ρ from hs))] with d hd
    let b := Trace.shells x pos d
    choose g q compact R rp e using fun j => Trace.normalize (b j)
    let H := ∏ j, R j
    have hp : 0 < H := Finset.prod_pos fun j _ => rp j
    have identity (y : Config n) : (∏ j, b j (y j)) = H * product g y := by
      simp only [e,Finset.prod_mul_distrib,H,product]
    have bound (t) (ht : t ∈ Icc δ T) (y) (ne : product g y ≠ 0) :
        L ≤ (f t).tensor n y := by
      apply lower t ht y
      by_contra d'
      have v : ¬ ∀ j, dist (y j) (x j) ≤ ρ := fun q => d' ((dist_pi_le_iff hρ.le).mpr q)
      obtain ⟨j,hj⟩ := not_forall.mp v
      have w : b j (y j) = 0 := (b j).zero_of_le_dist
        (le_trans (show (b j).rOut ≤ ρ from hd.le) (lt_of_not_ge hj).le)
      exact mul_ne_zero hp.ne' ne ((identity y).symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) w))
    have fin := test g q compact dp dt bound
    rw [PDF.expect] at fin
    change (∫ y, (∏ j, b j (y j)) * u y) = 0
    simp only [identity,mul_assoc,integral_const_mul]
    exact (congrArg (H * ·) fin).trans (mul_zero H)
  simp only [id_eq,MeasureTheory.setAverage_eq]
  exact ((congrArg (fun y : ℝ => (volume.real (closedBall x s))⁻¹ • y) z).trans
    (smul_zero _)).symm

theorem patch_thresholds {P : Config n → ℝ} {G : Config n → Prop}
    (e : ∀ L : ℝ, 0 < L → ∀ᵐ x, L < P x → G x) : ∀ᵐ x, 0 < P x → G x := by
  have j := ae_all_iff.mpr (fun k : ℕ => e (1 / ((k:ℝ)+1)) (by positivity))
  filter_upwards [j] with x hx px
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds px)).exists
  exact hx k hk

theorem PatchIdentity.endpoint (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hn : 0 < n) (r : Trace.Integrated γ T f a v) :
    v n T =ᵐ[law n (f T).prob] 0 := by
  have reg := (h.reference moment).toRegular
  have i : LocallyIntegrable (v n T) volume := by
    obtain ⟨m,D,d⟩ := r.slices n T (right_mem_Icc.mpr z.le)
    exact locallyIntegrable_iff.mpr fun s hs =>
      (integrableOn_const hs.measure_lt_top.ne).mono' m.aestronglyMeasurable (ae_of_all _ d)
  have e : ∀ᵐ x, 0 < (f T).tensor n x → v n T x = 0 := by
    refine patch_thresholds fun L lp => patch_separation z reg (L := L) i ?_
    intro g m _ δ dp dt lower
    obtain ⟨Z,_,j⟩ := split.weak_trace h info moment z c bp bd dual growth w b cap hn g m
      dp dt lp lower
    obtain ⟨D,dom⟩ := patch_domination g m lp lower
    exact j.endpoint (r.product_cont reg z g dp.le dom)
  rw [← PDF.prob_tensor]
  filter_upwards [((f T).tensor n).prob_pos,((f T).tensor n).ac.ae_le e] with x px hx
  exact hx px

end KacLandau.Hierarchy.Bridge
end
