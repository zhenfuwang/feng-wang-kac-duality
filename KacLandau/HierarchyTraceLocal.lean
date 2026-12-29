import KacLandau.HierarchyTraceStrong

/-!
# Local terminal tests without an unweighted continuity assumption

Near points of positive terminal density the moving tensor has a
uniform positive lower bound in a space-time neighborhood. Smooth
product tests supported there are covered by the moving L² estimate.
No global positive lower bound is needed.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Duality

variable {T γ B : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {C : Levels} {φ : Velocity → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → ℕ} {W : ∀ j, ℝ → Test (Config (K j))}

theorem tensor_joint (h : Regular f a) (p : 0 < T) (x : Config n) :
    ContinuousAt (fun z : ℝ × Config n => (f z.1).tensor n z.2) (T,x) := by
  obtain ⟨A,_,e⟩ := h.dt.bound 0 (T/2) (half_pos p) (T+1)
  simp only [PDF.tensor_apply]
  refine tendsto_finsetProd (f := fun i (z : ℝ × Config n) => f z.1 (z.2 i)) Finset.univ fun i _ => ?_
  have u : ContinuousAt (fun z : ℝ × Config n => f T (z.2 i)) (T,x) :=
    ((h.rap.space _ p).comp (show Continuous (fun z : ℝ × Config n => z.2 i) by fun_prop)).continuousAt
  have j : Tendsto (fun z : ℝ × Config n => f z.1 (z.2 i) - f T (z.2 i)) (𝓝 (T,x)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have d := (((continuous_fst (X := ℝ) (Y := Config n)).continuousAt
      (x := (T,x))).tendsto.sub_const T).norm.const_mul A
    simp only [sub_self,norm_zero,mul_zero] at d
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ d
    have j : Icc (T/2) (T+1) ∈ 𝓝 T := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [(continuous_fst.continuousAt (x := (T,x))).preimage_mem_nhds j] with z hz
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h.deriv t ((half_pos p).trans_le ht.1) (z.2 i)).hasDerivWithinAt)
      (fun t ht => by simpa using e t ht (z.2 i)) (mem_of_mem_nhds j) hz
  simpa only [sub_add_cancel,zero_add] using j.add u.tendsto

/-- Scalar assumptions concern finite integrated contractions only.
No continuity of product pairings or endpoint convergence is imposed. -/
def LocalTests (γ T : ℝ) (f : Curve) (a : ScalarField) (K : ι → ℕ)
    (l : Filter ι) (W : ∀ j, ℝ → Test (Config (K j))) (B : ℝ) (k n : ℕ) (C : Levels) :=
  ∀ g : Factors n, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    (∃ δ A, 0 ≤ δ ∧ δ < T ∧ ∀ t ∈ Icc δ T, ∀ x, product g x ≤ A * ((f t).tensor n) x) →
    ∃ z, IntervalIntegrable z volume 0 T ∧ SignedTests γ T f a K l W B k n (productPair C g) z

theorem LocalTests.trace (tests : LocalTests γ T f a K l W B k n C)
    (growth : Tendsto K l atTop) (pn : 0 < n) (p : 0 < T)
    (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (r : ∀ j, Represents γ T (observable k c bp bd (K j)) (W j))
    (u : Integrated γ T f a C) :
    C n T =ᵐ[law n (f T).prob] 0 := by
  have i : LocallyIntegrable (C n T) volume := by
    obtain ⟨m,A,b⟩ := u.slices n T (right_mem_Icc.mpr p.le)
    exact locallyIntegrable_iff.mpr fun s hs =>
      (integrableOn_const hs.measure_lt_top.ne).mono' m.aestronglyMeasurable (ae_of_all _ b)
  let P := (f T).tensor n
  rw [← PDF.prob_tensor]
  filter_upwards [P.prob_pos,P.ac.ae_le
    (IsUnifLocDoublingMeasure.ae_tendsto_average volume i 1)] with x px hx
  have a' := hx (fun _ : ℝ => x) id (l := 𝓝[>] (0:ℝ)) tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [id_eq,one_mul,mem_closedBall,dist_self] using (show 0 < t from ht).le)
  let L := P x / 2
  have lp : 0 < L := half_pos px
  obtain ⟨U,hu,V,hv,m⟩ := mem_nhds_prod_iff.mp
    ((tensor_joint h p x).preimage_mem_nhds (lt_mem_nhds (half_lt_self px)))
  obtain ⟨ε,ep,ue⟩ := nhds_basis_closedBall.mem_iff.mp hu
  obtain ⟨ρ,hρ,ve⟩ := nhds_basis_closedBall.mem_iff.mp hv
  let δ := max 0 (T-ε)
  have dp : 0 ≤ δ := le_max_left _ _
  have dt : δ < T := max_lt p (by linarith)
  have lower (t) (ht : t ∈ Icc δ T) (y) (hy : dist y x ≤ ρ) :
      L ≤ (f t).tensor n y := by
    have it : dist t T ≤ ε := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [(le_max_right 0 (T-ε)).trans ht.1]
    exact le_of_lt (m (show (t,y) ∈ U ×ˢ V from ⟨ue it,ve hy⟩))
  refine tendsto_nhds_unique a' (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with s sp hs
  have pos : 0 < s := sp
  have z : (∫ y in closedBall x s, C n T y) = 0 := by
    refine ball_of_eventually i x pos ?_
    have j := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
    rw [add_zero] at j
    filter_upwards [j.eventually (gt_mem_nhds (show s < ρ from hs))] with d hd
    let b := shells x pos d
    choose g q compact R rp e using fun j => normalize (b j)
    let H := ∏ j, R j
    have hp : 0 < H := Finset.prod_pos fun j _ => rp j
    have identity (y : Config n) : (∏ j, b j (y j)) = H * product g y := by
      simp only [e,Finset.prod_mul_distrib,H,product]
    have bound (t) (ht : t ∈ Icc δ T) (y) : product g y ≤ (H * L)⁻¹ * (f t).tensor n y := by
      rw [inv_mul_eq_div,le_div_iff₀ (mul_pos hp lp),← mul_assoc,mul_comm _ H,← identity]
      by_cases d' : dist y x ≤ ρ
      · exact (mul_le_of_le_one_left lp.le (Finset.prod_le_one (fun j _ => (b j).nonneg)
          (fun j _ => (b j).le_one))).trans (lower t ht y d')
      have v : ¬ ∀ j, dist (y j) (x j) ≤ ρ := fun q => d' ((dist_pi_le_iff hρ.le).mpr q)
      obtain ⟨j,hj⟩ := not_forall.mp v
      have w : b j (y j) = 0 := (b j).zero_of_le_dist
        (le_trans (show (b j).rOut ≤ ρ from hd.le) (lt_of_not_ge hj).le)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) w,zero_mul]
      exact ((f t).tensor n).nonneg y
    obtain ⟨z,iz,e'⟩ := tests g q compact ⟨δ,_,dp,dt,bound⟩
    have fin := (e'.ramps growth pn h lo hi c bp bd r).ending dp dt
      (u.product_cont h p g dp bound) iz
    rw [productPair, PDF.expect] at fin
    change (∫ y, (∏ j, b j (y j)) * C n T y) = 0
    simp only [identity,mul_assoc,integral_const_mul,fin,mul_zero]
  simp only [id_eq,MeasureTheory.setAverage_eq,z,smul_zero,Pi.zero_apply]

end KacLandau.Hierarchy.Trace
end
