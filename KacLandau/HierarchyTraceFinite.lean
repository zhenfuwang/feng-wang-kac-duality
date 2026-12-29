import KacLandau.HierarchyTrace
import KacLandau.HierarchyTerminalLimit

/-!
# Finite time traces for the actual backward evolution

All spatial tests are product probability laws. The weak continuity of
the dual at T is combined with L¹ continuity of each mixed product.
Terminal convergence is uniform in the product test and the active labels.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Cluster Scaling

variable {N n k : ℕ} {γ T A : ℝ} {f : Curve} {d : ScalarField}
  {g : Factors N} {W : ℝ → Test (Config N)} {w : Test (Config N)} {φ : Velocity → ℝ}

theorem mixed_cont (h : Regular f d) (g : Factors N) (s : Labels N) {t : ℝ} (p : 0 < t) :
    Tendsto (fun r => lOne ((product (mix g s (f r))).val -
      (product (mix g s (f t))).val)) (𝓝 t) (𝓝 0) := by
  let P (r) := product (mix g s (f r))
  have v (x : Config N) : Tendsto (fun r => P r x) (𝓝 t) (𝓝 (P t x)) := by
    refine tendsto_finsetProd (f := fun i r => mix g s (f r) i (x i)) univ fun i _ => ?_
    by_cases hi : i ∈ s
    · simpa only [mix,hi,↓reduceIte] using
        (tendsto_const_nhds (x := g i (x i)) (f := 𝓝 t))
    simpa only [mix,hi,↓reduceIte] using (h.deriv t p (x i)).continuousAt.tendsto
  have j : Tendsto (fun r => ∫ x, min (P r x) (P t x)) (𝓝 t)
      (𝓝 (∫ x, min (P t x) (P t x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (P t).val
      (.of_forall fun r => ((P r).int.inf (P t).int).1)
      (.of_forall fun r => ae_of_all _ fun x => ?_) (P t).int
      (ae_of_all _ fun x => (v x).min tendsto_const_nhds)
    rw [Real.norm_of_nonneg (le_min ((P r).nonneg x) ((P t).nonneg x))]
    exact min_le_right _ _
  simp only [min_self,PDF.mass] at j
  have u := (j.const_sub 1).const_mul 2
  rw [sub_self,mul_zero] at u
  exact u.congr fun r => by rw [PDF.overlap]; unfold P; ring

theorem cumulant_pair (g : Factors N) (P : PDF Velocity) (w : Test (Config N)) (s : Labels N) :
    (∫ x, cumulant P.prob w.val s x ∂(product g).prob) =
      contrast (fun z => pair (product (mix g z P)).val w) s := by
  have j (z : Labels N) : Integrable (marginal P.prob w.val z) (product g).prob := by
    refine (integrable_const (1:ℝ)).mono'
      (marginal_meas _ w.meas z).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact marginal_bound _ w.meas (fun x =>
      (Real.norm_eq_abs _).symm.le.trans (w.norm_le x)) z x
  simp only [cumulant,contrast,integral_finsetSum _ fun z _ => (j z).const_mul _,
    integral_const_mul,marginal_test]

theorem finite_cont (h : Regular f d) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (r : Represents γ T w W) (g : Factors N) (s : Labels N) {a : ℝ} (p : 0 < a) :
    ContinuousOn (testedCumulant g W f s) (Icc a T) := by
  unfold testedCumulant
  simp only [cumulant_pair,contrast]
  apply continuousOn_finsetSum
  intro z _
  apply continuousOn_const.mul
  intro t ht
  simp only [← r _ _ (product _).int]
  exact (master_consistent lo hi N).dense.joint
    (b := fun u => (product (mix g z (f u))).val) (r := fun u => T-u)
    w (product _).int (.of_forall fun _ => (product _).int)
    (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.sub continuous_id).continuousWithinAt,
        (eventually_mem_nhdsWithin).mono fun _ he => sub_nonneg.mpr he.2⟩)
    (sub_nonneg.mpr ht.2) ((mixed_cont h g z (p.trans_le ht.1)).mono_left nhdsWithin_le_nhds)

theorem finite_end (f : Curve) (r : Represents γ T w W) (g : Factors N) (s : Labels N) :
    testedCumulant g W f s T = ∫ x, cumulant (f T).prob w.val s x ∂(product g).prob := by
  rw [testedCumulant,cumulant_pair,cumulant_pair]
  refine congrArg (fun u => contrast u s) (funext fun z => ?_)
  rw [← r T _ (product _).int,sub_self,Scheme.zero _ (product _).int]

theorem end_point (P : PDF Velocity) (s : Labels N) (hs : s.card = n)
    (test : Integrable φ P.prob) (hk : k ≤ N) (x : Config N) :
    Scaling.weight N n * cumulant P.prob (Duality.terminal k φ) s x =
      terminalScaled P.prob k φ n N (fun i => x ((equivFinOfCardEq hs).symm i)) := by
  have hn : n ≤ N := hs ▸ (show s.card ≤ N by simpa using card_le_univ s)
  simp only [Scaling.weight,cumulant_terminal test hk,hs,terminalScaled,
    terminalProjection_eq test hk hn]
  have e := (equivFinOfCardEq hs).symm.prod_comp (fun i : s => φ (x i) - ∫ v, φ v ∂P.prob)
  rw [e,prod_coe_sort s (fun i => φ (x i) - ∫ v, φ v ∂P.prob)]

theorem end_limit {ι : Type*} {l : Filter ι} {K : ι → ℕ}
    (growth : Tendsto K l atTop) (n : ℕ)
    (g : ∀ j, Factors (K j)) (W : ∀ j, ℝ → Test (Config (K j)))
    (w : ∀ j, Test (Config (K j))) (r : ∀ j, Represents γ T (w j) (W j))
    (s : ∀ j, Labels (K j)) (hs : ∀ᶠ j in l, (s j).card = n)
    (hw : ∀ᶠ j in l, (w j).val = Duality.terminal k φ)
    (test : Integrable φ (f T).prob) (bd : ∀ x, |φ x| ≤ A) :
    Tendsto (fun j => Scaling.weight (K j) n * testedCumulant (g j) (W j) f (s j) T)
      l (𝓝 (finalData (f T).prob k φ n)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [growth.eventually (eventually_ge_atTop k),hs,hw,
    growth.eventually (Metric.tendstoUniformly_iff.mp (lemma_4_4 test bd k n) _ (half_pos he))]
      with j hj sj wj lj
  have i : Integrable (fun x => Scaling.weight (K j) n *
      cumulant (f T).prob (w j).val (s j) x) (product (g j)).prob := by
    apply Integrable.const_mul
    refine (integrable_const ((s j).powerset.card * (1:ℝ))).mono'
      (cumulant_meas _ (w j).meas _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact cumulant_bound _ (w j).meas (fun x =>
      (Real.norm_eq_abs _).symm.le.trans ((w j).norm_le x)) _ _
  rw [finite_end f (r j),← integral_const_mul,dist_eq_norm]
  let c := finalData (f T).prob k φ n
  have e : (∫ _ : Config (K j), c ∂(product (g j)).prob) = c := by simp
  change ‖_ - c‖ < _
  rw [← e,← integral_sub i (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (ae_of_all _ fun x => ?_)).trans_lt ?_
  · have d := (lj (fun i => x ((equivFinOfCardEq sj).symm i))).le
    rw [dist_comm,dist_eq_norm] at d
    rw [wj,end_point _ _ sj test hj]
    exact d
  rw [probReal_univ,mul_one]
  exact half_lt_self he

end KacLandau.Hierarchy.Trace
end
