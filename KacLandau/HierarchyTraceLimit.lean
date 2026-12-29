import KacLandau.HierarchyTraceFinite

/-!
# The terminal term in Corollary 4.3

The temporal tests on each of the fourteen contractions now reach the
right endpoint. The same subsequence gives the distributional equation,
an absolutely continuous scalar version, and the trace of Lemma 4.4.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Trace
open Scaling

variable {n N k : ℕ} {γ T A : ℝ} {f : Curve} {d : ScalarField}
  {φ : Velocity → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → ℕ}

def ramp (s T : ℝ) (u : ℝ → Term → ℝ) (i : Term) : ℝ :=
  ∫ t in s..T, (t-s)*u t i

theorem integrate_tested {s : ℝ} {u : ℝ → Term → ℝ}
    (i : ∀ j, IntervalIntegrable (fun t => u t j) volume s T) :
    (∫ t in s..T, (t-s)*tested n N (u t)) = tested n N (ramp s T u) := by
  simp only [tested,ramp,mul_sum,mul_left_comm (_-s) (coefficient _ _ _)]
  have c : ContinuousOn (fun t => t-s) (uIcc s T) := (continuous_id.sub continuous_const).continuousOn
  rw [intervalIntegral.integral_finsetSum (fun j _ => ((i j).continuousOn_mul c).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- It suffices that the tested time integrals of the normalized
contractions converge. The formula for the limiting contraction is
required only after integration, allowing changes of variables in space. -/
theorem ramp_limit (growth : Tendsto K l atTop) (n : ℕ)
    {Y : ι → ℝ → ℝ} {b : ℝ} {y z : ℝ → ℝ} (u : ι → ℝ → Term → ℝ)
    (endp : Tendsto (fun j => Scaling.weight (K j) n * Y j T) l (𝓝 b))
    (cont : ∀ s ∈ Ioo 0 T, ∀ᶠ j in l, ContinuousOn (Y j) (Icc s T))
    (eq : ∀ s ∈ Ioo 0 T, ∀ᶠ j in l, ∀ t ∈ Ioo s T,
      HasDerivAt (Y j) (tested n (K j) (u j t)) t)
    (int : ∀ s ∈ Ioo 0 T, ∀ᶠ j in l, ∀ i, IntervalIntegrable (fun t => u j t i) volume s T)
    (cx : ∀ s ∈ Ioo 0 T, Tendsto (fun j =>
      Scaling.weight (K j) n * ∫ t in s..T, Y j t) l (𝓝 (∫ t in s..T, y t)))
    (con : ∀ s ∈ Ioo 0 T, ∃ v : Term → ℝ, (∀ i, Tendsto
      (fun j => rescale n (K j) (ramp s T (u j)) i) l (𝓝 (v i))) ∧
      limiting n v = ∫ t in s..T, (t-s)*z t) :
    Ramps T y z b := by
  intro s hs
  obtain ⟨v,hv,e⟩ := con s hs
  rw [← e]
  refine tendsto_nhds_unique (cx s hs) (((endp.const_mul (T-s)).sub
    (tested_limit growth n (u := fun j => ramp s T (u j)) hv)).congr' ?_)
  filter_upwards [cont s hs,eq s hs,int s hs] with j cj ej ij
  have k : IntervalIntegrable (fun t => tested n (K j) (u j t)) volume s T :=
    IntervalIntegrable.sum terms fun i _ => (ij i).const_mul _
  rw [ramp_finite hs.2 cj ej k,integrate_tested ij]
  ring

/-- The finite hierarchy and its actual terminal statistic imply the
trace of the distributional limit. No limit at a single time is assumed. -/
theorem distributional_trace (growth : Tendsto K l atTop) (n : ℕ)
    (p : 0 < T) (h : Regular f d) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (g : ∀ j, Factors (K j)) (profile : ∀ j i, Profile (g j i).val)
    (W : ∀ j, ℝ → Test (Config (K j))) (w : ∀ j, Test (Config (K j)))
    (r : ∀ j, Represents γ T (w j) (W j))
    (s : ∀ j, Labels (K j)) (hs : ∀ᶠ j in l, (s j).card = n)
    (hw : ∀ᶠ j in l, (w j).val = Duality.terminal k φ)
    (test : Integrable φ (f T).prob) (bd : ∀ x, |φ x| ≤ A)
    (u : ι → ℝ → Term → ℝ)
    (split : ∀ a ∈ Ioo 0 T, ∀ᶠ j in l, ∀ t ∈ Ioo a T,
      Contractions γ (g j) (W j) f d (s j) t (u j t))
    (int : ∀ a ∈ Ioo 0 T, ∀ᶠ j in l, ∀ i, IntervalIntegrable (fun t => u j t i) volume a T)
    {y z : ℝ → ℝ} (i : IntervalIntegrable y volume 0 T) (jz : IntervalIntegrable z volume 0 T)
    (cx : ∀ a ∈ Ioo 0 T, Tendsto (fun j => Scaling.weight (K j) n *
      ∫ t in a..T, testedCumulant (g j) (W j) f (s j) t) l (𝓝 (∫ t in a..T, y t)))
    (con : ∀ a ∈ Ioo 0 T, ∃ v : Term → ℝ, (∀ i, Tendsto
      (fun j => rescale n (K j) (ramp a T (u j)) i) l (𝓝 (v i))) ∧
      limiting n v = ∫ t in a..T, (t-a)*z t) :
    ∃ Y : ℝ → ℝ, AbsolutelyContinuousOnInterval Y 0 T ∧
      y =ᵐ[volume.restrict (Icc 0 T)] Y ∧
      (∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt Y (z t) t) ∧
      Y T = finalData (f T).prob k φ n := by
  have e := end_limit growth n g W w r s hs hw test bd
  have b : Ramps T y z (finalData (f T).prob k φ n) := by
    refine ramp_limit growth n (Y := fun j => testedCumulant (g j) (W j) f (s j)) u e
      (fun _ ha => .of_forall fun j => finite_cont h lo hi (r j) _ _ ha.1) ?_ int cx con
    intro a ha
    filter_upwards [growth.eventually (eventually_ge_atTop 1),hs,split a ha] with j hj sj dj t ht
    have dt := dj t ht
    unfold Contractions at dt
    rw [← sj,dt.tested_eq]
    exact (finite_hierarchy hj (profile j) h lo hi (r j) ⟨ha.1.trans ht.1,ht.2⟩ (s j)).2
  refine ⟨_,version_ac _ jz,b.recover p i jz,?_,version_end⟩
  rw [← uIcc_of_le p.le]
  exact version_deriv _ jz

end KacLandau.Hierarchy.Trace
end
