import KacLandau.AppendixNextPatch

/-! # Cutoffs supported away from every pair collision -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


variable {r : ℝ}

def factor (l : Label n) (x : Config n) :=
  if l.1 = l.2.1 then 1 else 1 - avoid 0 (rel l x)

def holes (x : Config n) := ∏ l, factor l x

def layer (k : ℕ) (r : ℝ) (x : Config n) := shellCut k x * holes (r⁻¹ • x)

theorem factor_diff : ContDiff ℝ 1 (factor l) := by
  unfold factor
  split
  · exact contDiff_const
  have d : ContDiff ℝ 1 (rel l) := by unfold rel; fun_prop
  exact contDiff_const.sub ((avoid 0).contDiff.comp d)

theorem holes_diff (r : ℝ) : ContDiff ℝ 1 (fun x : Config n => holes (r⁻¹ • x)) :=
  (contDiff_prod (f := factor) (fun l _ => factor_diff l)).comp (by fun_prop)

theorem layer_diff (k : ℕ) (r : ℝ) : ContDiff ℝ 1 (layer k r (n := n)) :=
  ((shellCut_smooth k).of_le (by decide)).mul (holes_diff r)

theorem layer_compact (k : ℕ) (r : ℝ) : HasCompactSupport (layer k r (n := n)) :=
  (shellCut_support k).mul_right

theorem factor_range (x : Config n) : factor l x ∈ Icc (0:ℝ) 1 := by
  unfold factor
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨sub_nonneg.mpr (avoid 0).le_one,sub_le_self _ (avoid 0).nonneg⟩

theorem holes_range (s : Finset (Label n)) (x : Config n) :
    ∏ l ∈ s, factor l x ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun l _ => (factor_range l x).1,
    Finset.prod_le_one (fun l _ => (factor_range l x).1) (fun l _ => (factor_range l x).2)⟩

theorem layer_range (k : ℕ) (r : ℝ) (x : Config n) :
    layer k r x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := holes_range Finset.univ (r⁻¹ • x)
  exact ⟨mul_nonneg (shellCut_nn _ _) a,
    (mul_le_of_le_one_right (shellCut_nn _ _) b).trans (shellCut_le _ _)⟩

theorem rel_scale (p : 0 < r) (x : Config n) :
    ‖rel l (r⁻¹ • x)‖ = ‖rel l x‖ / r := by
  simp [rel,← smul_sub,norm_smul,abs_of_pos p,div_eq_inv_mul]

theorem layer_small (k : ℕ) (p : 0 < r) {x : Config n} (e : l.1 ≠ l.2.1)
    (b : ‖rel l x‖ ≤ r) : layer k r x = 0 := by
  have j : avoid 0 (rel l (r⁻¹ • x)) = 1 := by
    apply (avoid 0).one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,rel_scale l p]
    simpa [avoid,radius] using (div_le_one p).mpr b
  have z : factor l (r⁻¹ • x) = 0 := by simp [factor,e,j]
  rw [layer,holes,Finset.prod_eq_zero (Finset.mem_univ l) z,mul_zero]

theorem layer_support (k : ℕ) (p : 0 < r) {x : Config n} (hx : x ∈ tsupport (layer k r))
    (e : l.1 ≠ l.2.1) : r ≤ ‖rel l x‖ := by
  refine closure_minimal (s := Function.support (layer k r)) ?_
    (isClosed_le continuous_const (rel_cont l).norm) hx
  intro y hy
  exact le_of_not_gt fun h => hy (layer_small l k p e h.le)

theorem layer_away (n k : ℕ) (p : 0 < r) : Away (layer k r (n := n)) :=
  ⟨r,p,fun _ hx l => layer_support l k p hx⟩

theorem layer_large (k : ℕ) (p : 0 < r) {x : Config n}
    (b : ∀ l : Label n, l.1 ≠ l.2.1 → 2*r ≤ ‖rel l x‖) :
    layer k r x = shellCut k x := by
  have z (l : Label n) : factor l (r⁻¹ • x) = 1 := by
    unfold factor
    split
    · rfl
    next h =>
      have e : avoid 0 (rel l (r⁻¹ • x)) = 0 := by
        apply (avoid 0).zero_of_le_dist
        rw [dist_zero_right,rel_scale l p]
        simpa [avoid,radius] using (le_div_iff₀ p).mpr (b l h)
      rw [e,sub_zero]
  simp [layer,holes,z]

theorem layer_active (k : ℕ) (p : 0 < r) {x : Config n} (h : tangent l (layer k r) x ≠ 0) :
    x ∈ tsupport (layer k r) ∧ ∃ j : Label n, j.1 ≠ j.2.1 ∧ ‖rel j x‖ ≤ 2*r := by
  refine ⟨by_contra fun a => h (tangent_zero l a),?_⟩
  by_contra! b
  have e : layer k r =ᶠ[𝓝 x] shellCut k := by
    have d : ∀ᶠ y in 𝓝 x, ∀ j : Label n, j.1 ≠ j.2.1 → 2*r < ‖rel j y‖ := by
      rw [eventually_all]
      intro j
      by_cases t : j.1 = j.2.1
      · exact Eventually.of_forall fun _ ht => (ht t).elim
      exact ((rel_cont j).norm.continuousAt.eventually (lt_mem_nhds (b j t))).mono fun _ hy _ => hy
    exact d.mono fun _ hy => layer_large k p fun j t => (hy j t).le
  have a := ((shellCut_smooth k).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
    0 (hit_deriv l x 0)
  have v : shellCut k ∘ (fun s => hit l s x) = fun _ => shellCut k x :=
    funext (shellCut_hit k l x)
  rw [v,show hit l 0 x = x from collide_zero _ _ _ _ _] at a
  exact h (by rw [tangent,e.fderiv_eq]; exact a.unique (hasDerivAt_const _ _))


theorem factor_lip : ∃ C : NNReal, LipschitzWith C (factor l) := by
  obtain ⟨A,b⟩ := ((avoid 0).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((avoid 0).contDiff (n := 1) |>.continuous_fderiv (by decide))
  let D : NNReal := ⟨A,(norm_nonneg _).trans (b 0)⟩
  have h : LipschitzWith D (avoid 0) :=
    lipschitzWith_of_nnnorm_fderiv_le ((avoid 0).contDiff.differentiable one_ne_zero)
      (fun x => b x)
  refine ⟨D*2,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases e : l.1 = l.2.1
  · simp only [factor,ite_eq_left e,dist_self]; positivity
  simp only [factor,ite_eq_right e,dist_sub_left,NNReal.coe_mul,NNReal.coe_ofNat]
  refine (h.dist_le_mul _ _).trans ?_
  rw [dist_eq_norm,dist_eq_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (near l x y) (by positivity)

theorem prod_lip (s : Finset (Label n)) :
    ∃ C : NNReal, LipschitzWith C (fun x => ∏ j ∈ s, factor j x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,LipschitzWith.of_dist_le_mul fun x y => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨A,a⟩ := factor_lip j
    obtain ⟨B,b⟩ := ih
    refine ⟨A+B,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Finset.prod_insert hj,NNReal.coe_add,add_mul]
    let g := fun x => ∏ i ∈ s, factor i x
    refine (dist_triangle _ (factor j y * g x) _).trans (add_le_add ?_ ?_)
    · rw [Real.dist_eq,← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (holes_range s x).1]; exact (holes_range s x).2)).trans
          (by simpa only [Real.dist_eq] using a.dist_le_mul x y)
    rw [Real.dist_eq,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      rw [abs_of_nonneg (factor_range j y).1]; exact (factor_range j y).2)).trans
        (by simpa only [Real.dist_eq] using b.dist_le_mul x y)

theorem layer_X (k : ℕ) (_p : 0 < r) (x : Config n) :
    tangent l (layer k r) x = shellCut k x *
      tangent l (fun y => holes (r⁻¹ • y)) x :=
  tangent_invariant l ((shellCut_smooth k).of_le (by decide))
    (fun s y => shellCut_hit k l y s) (holes_diff r) x

theorem layer_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) {r : ℝ}, 0 < r → ∀ (l : Label n) x,
    |tangent l (layer k r) x| ≤ shellCut k x * ((C/r)*‖rel l x‖) := by
  obtain ⟨A,a⟩ := prod_lip (Finset.univ (α := Label n))
  refine ⟨A,A.coe_nonneg,fun k r p l x => ?_⟩
  have d : LipschitzWith (A*‖r⁻¹‖₊) (fun y : Config n => holes (r⁻¹ • y)) := by
    refine a.comp (LipschitzWith.of_dist_le_mul fun y z => ?_)
    simp only [dist_eq_norm,← smul_sub,norm_smul,coe_nnnorm,le_refl]
  have e := norm_fderiv_le_of_lipschitz (x₀ := x) ℝ d
  simp only [NNReal.coe_mul,coe_nnnorm,norm_eq_abs,abs_inv,abs_of_pos p,← div_eq_mul_inv] at e
  rw [layer_X l k p,abs_mul,abs_of_nonneg (shellCut_nn _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (shellCut_nn _ _)
  rw [tangent,← norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul e (firstV_norm _ _) (norm_nonneg _) (by positivity))

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
