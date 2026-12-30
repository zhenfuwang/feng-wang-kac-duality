import KacLandau.AppendixNextLocal

/-! # Smooth invariant rates on compact sets separated from pair collisions -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

variable {M γ T : ℝ} {u : ℝ → Config n → ℝ}
  {W : Label n → Config n → ℝ}

def Away (χ : Config n → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport χ, ∀ l : Label n, l.1 ≠ l.2.1 → δ ≤ ‖rel l x‖

def rate (γ : ℝ) (l : Label n) (x : Config n) :=
  if l.1 = l.2.1 then 1 else fullRate γ l x

theorem rate_nn (γ : ℝ) (x : Config n) : 0 ≤ rate γ l x := by
  unfold rate fullRate
  split <;> positivity

theorem near (x y : Config n) : ‖rel l x - rel l y‖ ≤ 2 * ‖x-y‖ := by
  rw [rel,rel,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (x-y) _) (norm_le_pi_norm (x-y) _))

def cutRate (γ : ℝ) (k j : ℕ) (l : Label n) (x : Config n) :=
  shellCut k x * (if l.1 = l.2.1 then 1 else (1 - hole j (‖rel l x‖ ^ 2))) * rate γ l x

theorem cutRate_diff (γ : ℝ) (k j : ℕ) : ContDiff ℝ 1 (cutRate γ k j l) := by
  unfold cutRate
  by_cases q : l.1 = l.2.1
  · simpa only [rate,ite_eq_left q,mul_one] using
      (show ContDiff ℝ 1 (fun x : Config n => shellCut k x * (1:ℝ) * 1) from
        (((shellCut_smooth k).of_le (by decide)).mul contDiff_const).mul contDiff_const)
  simp only [rate,ite_eq_right q]
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases h : ‖rel l x‖ = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(rel_cont l).norm.continuousAt.eventually
      (gt_mem_nhds (show ‖rel l x‖ < radius j by rw [h]; exact radius_pos j))] with y hy
    have b : hole j (‖rel l y‖^2) = 1 := by
      apply (hole j).one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    simp [b]
  have a : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  have b : ContDiffAt ℝ 1 (fullRate γ l) x :=
    ((a.contDiffAt.norm ℝ (norm_ne_zero_iff.mp h)).rpow_const_of_ne h).div_const _
  exact ((((shellCut_smooth k).of_le (by decide)).mul
    (contDiff_const.sub ((hole j).contDiff.comp (a.norm_sq ℝ)))).contDiffAt).mul b

theorem build_full (γ : ℝ) (k : HasCompactSupport χ) (a : Away χ) :
    ∃ W : Label n → Config n → ℝ, (∀ l, Patch l χ (W l)) ∧
      (∀ᶠ m in atTop, Good γ χ W m) ∧
      ∀ x ∈ tsupport χ, ∀ l, W l x = rate γ l x := by
  obtain ⟨δ,p,b⟩ := a
  obtain ⟨R,r⟩ := k.isCompact.bddAbove_image continuous_norm.continuousOn
  obtain ⟨B,v⟩ := (isCompact_closedBall (0 : Config n) (R+1)).bddAbove_image
    energy_cont.continuousOn
  obtain ⟨q,hq⟩ := exists_nat_gt B
  obtain ⟨j,hj⟩ := (radius_lim.eventually (gt_mem_nhds (show 0 < δ/4 by positivity))).exists
  let W := cutRate γ q j (n := n)
  have e (x y : Config n) (hx : x ∈ tsupport χ)
      (hy : ‖x-y‖ ≤ min 1 (δ/4)) (l : Label n) : W l y = rate γ l y := by
    have z : ‖x‖ ≤ R := r (mem_image_of_mem _ hx)
    have t : y ∈ Metric.closedBall (0 : Config n) (R+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      linarith [(abs_le.mp (abs_norm_sub_norm_le x y)).1,le_min_iff.mp hy |>.1]
    have g : energy y ≤ B := v (mem_image_of_mem _ t)
    have f : shellCut q y = 1 := by
      apply (shellBump q).one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
      change energy y ≤ q + 1
      linarith
    simp only [W,cutRate,f,one_mul]
    split
    · rw [one_mul]
    next h =>
      have z' : 2*radius j ≤ ‖rel l y‖ := by
        linarith [near l x y,b x hx l h,(abs_le.mp (abs_norm_sub_norm_le (rel l x) (rel l y))).2,
          le_min_iff.mp hy |>.2]
      have s : hole j (‖rel l y‖^2) = 0 := by
        apply (hole j).zero_of_le_dist
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (by have := radius_pos j; positivity) z' 2
      rw [s,sub_zero,one_mul]
  have z (x : Config n) (hx : x ∈ tsupport χ) (l : Label n) : W l x = rate γ l x :=
    e x x hx (by rw [sub_self,norm_zero]; positivity) l
  refine ⟨W,fun l => ⟨cutRate_diff l γ q j,(shellCut_support q).mul_right.mul_right,
    ?_,?_,?_⟩,?_,?_⟩
  · intro s x
    simp only [W,cutRate,shellCut_hit,norm_rel_hit,rate,fullRate]
  · intro x
    dsimp only [W,cutRate]
    refine mul_nonneg (mul_nonneg (shellCut_nn _ _) ?_) (rate_nn _ _ _)
    split
    · exact zero_le_one
    exact sub_nonneg.mpr (hole j).le_one
  · by_cases w : (tsupport χ).Nonempty
    · obtain ⟨x,hx,t⟩ := k.isCompact.exists_isMinOn w (cutRate_diff l γ q j).continuous.continuousOn
      refine ⟨W l x,?_,fun y hy => t hy⟩
      rw [z x hx,rate]
      split
      · exact one_pos
      next h =>
        have := p.trans_le (b x hx l h)
        have : 0 < (n:ℝ) := by exact_mod_cast l.1.pos
        unfold fullRate
        positivity
    exact ⟨1,one_pos,fun x hx => (w ⟨x,hx⟩).elim⟩
  · filter_upwards [radius_lim.eventually (gt_mem_nhds
      (show 0 < min 1 (δ/4) by positivity))] with m hm
    intro x hx y
    rw [← master_eq γ (test_diff m x),master]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [reflect]
    by_cases h : l.1 = l.2.1
    · simp [angular_eq _ _ _ (test_diff m x),curvature,firstV,secondV,h]
    by_cases t : ‖x-y‖ ≤ min 1 (δ/4)
    · rw [e x y (subset_tsupport χ hx) t l,rate,ite_eq_right h,fullRate]
      ring
    have u' : test m x =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_const.sub continuous_id).norm.continuousAt.eventually
        (lt_mem_nhds (show radius m < ‖x-y‖ from hm.trans (lt_of_not_ge t)))] with v hv
      have r' : raw m (x-v) = 0 := by_contra fun w => (raw_small m w).not_ge hv.le
      simp [test,kernel,r']
    have h' : orbit l (test m x) y =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
      u'.comp_tendsto (by simpa only [hit,collide_zero] using (hit_cont l y).tendsto 0)
    have h'' : angular l (test m x) y = 0 := by
      rw [angular,h'.deriv.deriv_eq]; simp
    simp [h'']
  exact z

theorem build (γ : ℝ) (k : HasCompactSupport χ) (a : Away χ) :
    ∃ W : Label n → Config n → ℝ, (∀ l, Patch l χ (W l)) ∧
      (∀ᶠ m in atTop, Good γ χ W m) ∧
      ∀ l x, price l χ (W l) x = price l χ (rate γ l) x := by
  obtain ⟨W,q,g,z⟩ := build_full γ k a
  refine ⟨W,q,g,?_⟩
  intro l x
  by_cases h : x ∈ tsupport χ
  · rw [price,price,z x h]
  simp [price,tangent_zero l h]

theorem patch_energy (h : Flow γ M T u) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ)
    (a : Away χ) (v : ∀ x, |χ x| ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, χ x ^ 2 * u t x ^ 2) ≤ t * (4*M^2 * ∑ l, ∫ x, price l χ (rate γ l) x) := by
  obtain ⟨W,q,g,e⟩ := build γ k a
  simpa only [e] using local_energy h q g c k v ht

theorem patch_int (γ : ℝ) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (a : Away χ) :
    Integrable (price l χ (rate γ l)) := by
  obtain ⟨W,q,_,e⟩ := build γ k a
  rw [← show price l χ (W l) = price l χ (rate γ l) from funext (e l)]
  exact price_int l c k (q l).diff.continuous

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
