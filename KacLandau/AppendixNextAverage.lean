import KacLandau.AppendixNextLayer
import KacLandau.AppendixNextVolume


/-! # Disjoint transition regions and averaged cutoffs at the Coulomb endpoint -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


def width (j : ℕ) := ((1:ℝ)/4)^j
theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem width_le (j : ℕ) : width j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem width_anti : Antitone width := pow_right_anti₀ (by norm_num) (by norm_num)
theorem width_lim : Tendsto width atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def avg (k m : ℕ) (x : Config n) :=
  (m:ℝ)⁻¹ * ∑ j ∈ Finset.range m, layer k (width (j+m)) x

theorem avg_diff (k : ℕ) : ContDiff ℝ 1 (avg k m (n := n)) :=
  contDiff_const.mul (ContDiff.sum fun j _ => layer_diff k (width (j+m)))

theorem avg_compact (k : ℕ) : HasCompactSupport (avg k m (n := n)) :=
  HasCompactSupport.intro (shellCut_support k).isCompact fun x hx =>
    by simp [avg,layer,image_eq_zero_of_notMem_tsupport hx]

theorem avg_range (k : ℕ) (x : Config n) : |avg k m x| ≤ 1 := by
  have p := Finset.sum_nonneg (s := Finset.range m)
    (fun j _ => (layer_range k (width (j+m)) x).1)
  unfold avg
  rw [abs_of_nonneg (mul_nonneg (by positivity) p)]
  have b : (∑ j ∈ Finset.range m, layer k (width (j+m)) x) ≤ (m:ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.range m)
      (fun j _ => (layer_range k (width (j+m)) x).2)
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans inv_mul_le_one

theorem avg_away (n k : ℕ) : Away (avg k m (n := n)) := by
  refine ⟨width (m+m),width_pos _, fun x hx l a => ?_⟩
  refine closure_minimal (s := Function.support (avg k m)) ?_
    (isClosed_le continuous_const (rel_cont l).norm) hx
  intro y hy
  change width (m+m) ≤ ‖rel l y‖
  by_contra! b
  apply hy
  rw [avg,Finset.sum_eq_zero,mul_zero]
  intro j hj
  exact layer_small l k (width_pos _) a (le_trans (show ‖rel l y‖ ≤ _ from b.le)
    (width_anti (Nat.add_le_add_right (Finset.mem_range.mp hj).le m)))

theorem avg_lim (n k : ℕ) : ∀ᵐ x : Config n, Tendsto (fun m => avg k m x)
    atTop (𝓝 (shellCut k x)) := by
  filter_upwards [separate n] with x hx
  have e : ∀ᶠ j in atTop, ∀ l : Label n, l.1 ≠ l.2.1 → 2*width j ≤ ‖rel l x‖ := by
    rw [eventually_all]
    intro l
    by_cases d : l.1 = l.2.1
    · exact Eventually.of_forall fun _ a => (a d).elim
    filter_upwards [width_lim.eventually (gt_mem_nhds (half_pos (hx l d)))] with j hj
    intro _
    linarith
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with m hm hp
  have d (i : ℕ) : layer k (width (i+m)) x = shellCut k x :=
    layer_large k (width_pos _) (h _ (hm.trans (Nat.le_add_left _ _)))
  have u : (m:ℝ) ≠ 0 := by positivity
  simp only [avg,d,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ u,one_mul]

theorem disjoint (k : ℕ) {x : Config n} {i j : ℕ} (h : i < j)
    (a : tangent l (layer k (width i)) x ≠ 0) (b : tangent l (layer k (width j)) x ≠ 0) :
    False := by
  obtain ⟨hx,_⟩ := layer_active l k (width_pos i) a
  obtain ⟨_,d,e,t⟩ := layer_active l k (width_pos j) b
  have v := width_anti (show i+1 ≤ j from h)
  rw [show width (i+1) = width i * (1/4) by rw [width,width,pow_succ]] at v
  linarith [layer_support d k (width_pos i) hx e,width_pos i]

theorem avg_X (k : ℕ) (x : Config n) :
    tangent l (avg k m) x =
      (m:ℝ)⁻¹ * ∑ j ∈ Finset.range m, tangent l (layer k (width (j+m))) x := by
  have d (j) := ((layer_diff k (width (j+m))).differentiable one_ne_zero x).hasFDerivAt
  have e := (HasFDerivAt.fun_sum (u := Finset.range m) (fun j _ => d j)).const_smul
    (m:ℝ)⁻¹
  unfold tangent avg
  erw [e.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,_root_.sum_apply]

theorem avg_price (γ : ℝ) (k : ℕ) (x : Config n) :
    price l (avg k m) (rate γ l) x =
      ((m:ℝ)⁻¹)^2 * ∑ j ∈ Finset.range m, price l (layer k (width (j+m))) (rate γ l) x := by
  unfold price
  rw [avg_X,mul_pow,← Finset.mul_sum,mul_left_comm (rate γ l x)]
  by_cases h : ∃ j ∈ Finset.range m, tangent l (layer k (width (j+m))) x ≠ 0
  · obtain ⟨j,hj,e⟩ := h
    have b : ∀ i ∈ Finset.range m, i ≠ j → tangent l (layer k (width (i+m))) x = 0 := by
      intro i _ hij
      by_contra g
      exact (lt_or_gt_of_ne hij).elim (fun u => disjoint l k (Nat.add_lt_add_right u m) g e) (fun u => disjoint l k (Nat.add_lt_add_right u m) e g)
    rw [Finset.sum_eq_single_of_mem j hj b,
      Finset.sum_eq_single_of_mem j hj (fun i hi a => by rw [b i hi a]; simp)]
  push Not at h
  rw [Finset.sum_eq_zero h,Finset.sum_eq_zero (fun i hi => by rw [h i hi]; simp)]
  simp

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
