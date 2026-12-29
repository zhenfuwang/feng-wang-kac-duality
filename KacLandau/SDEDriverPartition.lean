import KacLandau.SDEDriverTruncate

/-!
# Pathwise integration by parts with bounded predictable weights

The error of a left-point sum is controlled by moduli of continuity on
each individual path, and by the first moment of its total variation.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE.Driver

def prim (g : ℝ → ℝ) (t : ℝ) := ∫ u in Ioc 0 t, g u
def mass (g : ℝ → ℝ) (t : ℝ) := prim (fun u => |g u|) t
def corr (R : ℝ) (Y g : ℝ → ℝ) (t : ℝ) :=
  quad R (prim g t) - 2 * Y t * clip R (prim g t) + 2 * prim (Y * g) t
def comp (Y g : ℝ → ℝ) (t : ℝ) := Y t - prim g t
def step (R : ℝ) (Y g : ℝ → ℝ) (a b : ℝ) :=
  2 * clip R (prim g a) * (comp Y g a - comp Y g b)

variable {g Y : ℝ → ℝ} {a b t s R C ε : ℝ}

theorem prim_gap (i : IntegrableOn g (Ioc 0 t)) (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ t) :
    prim g b - prim g a = ∫ u in Ioc a b, g u := by
  have e := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (i.mono_set (Ioc_subset_Ioc le_rfl (l.trans h)))
    (i.mono_set (Ioc_subset_Ioc p h))
  rw [Ioc_union_Ioc_eq_Ioc p l] at e
  simp only [prim,e,add_sub_cancel_left]

theorem mass_nn (g : ℝ → ℝ) (t : ℝ) : 0 ≤ mass g t :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem mass_mono (i : IntegrableOn g (Ioc 0 t)) (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ t) :
    mass g a ≤ mass g b := by
  apply sub_nonneg.mp
  rw [mass,mass,prim_gap i.abs p l h]
  exact integral_nonneg fun _ => abs_nonneg _

theorem prim_le (g : ℝ → ℝ) (t : ℝ) : |prim g t| ≤ mass g t :=
  abs_integral_le_integral_abs

theorem mul_int (i : IntegrableOn g (Ioc 0 t)) (c : Continuous Y) (d : ∀ u, |Y u| ≤ C) :
    IntegrableOn (Y*g) (Ioc 0 t) :=
  i.bdd_mul c.measurable.aestronglyMeasurable (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]
    exact d u)

theorem gap_bound (i : IntegrableOn g (Ioc 0 t)) (c : Continuous Y) (d : ∀ u, |Y u| ≤ C)
    (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ t) (r : 0 ≤ R) (e : 0 ≤ ε)
    (f : |clip R (prim g b) - clip R (prim g a)| ≤ ε)
    (v : ∀ u ∈ Ioc a b, |Y u - Y b| ≤ ε) :
    |corr R Y g b - corr R Y g a - step R Y g a b| ≤
    (4*ε + if mass g t ≤ R then 0 else 4*C) * (mass g b - mass g a) := by
  have dA : |prim g b - prim g a| ≤ mass g b - mass g a := by
    rw [prim_gap i p l h,mass,mass,prim_gap i.abs p l h]
    exact abs_integral_le_integral_abs
  have dS := sub_nonneg.mpr (mass_mono i p l h)
  have dy : |prim (Y*g) b - prim (Y*g) a - Y b * (prim g b - prim g a)| ≤
      ε * (mass g b - mass g a) := by
    have j := i.mono_set (Ioc_subset_Ioc p h)
    have k := (mul_int i c d).mono_set (Ioc_subset_Ioc p h)
    rw [prim_gap (mul_int i c d) p l h,prim_gap i p l h,mass,mass,prim_gap i.abs p l h,
      ← integral_const_mul,← integral_const_mul,← integral_sub k (j.const_mul _)]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (k.sub (j.const_mul _)).abs
      (j.abs.const_mul _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [Pi.mul_apply,← sub_mul,abs_mul]
    gcongr
    exact v u hu
  have w : |2 * Y b * ((prim g b - prim g a) - (clip R (prim g b)-clip R (prim g a)))| ≤
      (if mass g t ≤ R then 0 else 4*C) * (mass g b - mass g a) := by
    split_ifs with z
    · rw [clip_eq ((prim_le g b).trans ((mass_mono i (p.trans l) h le_rfl).trans z)),
        clip_eq ((prim_le g a).trans ((mass_mono i p (l.trans h) le_rfl).trans z))]
      simp
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (d b) (by norm_num))
        ((abs_sub _ _).trans (add_le_add dA ((clip_diff _ _ _).trans dA)))
        (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans (d b)))).trans ?_
      exact le_of_eq (by ring)
  have q := (quad_diff r (prim g a) (prim g b)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left f (by norm_num)) dA
      (abs_nonneg _) (mul_nonneg (by norm_num) e))
  apply abs_le.mpr
  unfold corr step comp
  constructor <;> linarith only [abs_le.mp q,abs_le.mp dy,abs_le.mp w]

def mesh (s t : ℝ) (m : ℕ) := (t - s) / (m + 1 : ℝ)
def node (s t : ℝ) (m k : ℕ) := s + k * mesh s t m
def approx (s t R : ℝ) (Y g : ℝ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), step R Y g (node s t m k) (node s t m (k+1))
def rest (C R : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (if mass g t ≤ R then 0 else 4*C) * mass g t
def defect (s t C R : ℝ) (Y g : ℝ → ℝ) (m : ℕ) :=
  max 0 (|corr R Y g t - corr R Y g s - approx s t R Y g m| - rest C R g t)

theorem node_zero (s t : ℝ) (m : ℕ) : node s t m 0 = s := by simp [node]
theorem node_top (s t : ℝ) (m : ℕ) : node s t m (m+1) = t := by
  simp only [node,mesh,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem mesh_nn (l : s ≤ t) (m : ℕ) : 0 ≤ mesh s t m :=
  div_nonneg (sub_nonneg.mpr l) (by positivity)
theorem node_le (l : s ≤ t) (m : ℕ) : Monotone (node s t m) := by
  intro a b k
  unfold node
  gcongr
  exact mesh_nn l m

theorem node_ge (l : s ≤ t) (m k : ℕ) : s ≤ node s t m k :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (mesh_nn l m))

theorem defect_bound (i : IntegrableOn g (Ioc 0 t)) (c : Continuous Y) (d : ∀ u, |Y u| ≤ C)
    (p : 0 ≤ s) (l : s ≤ t) (r : 0 ≤ R) (e : 0 ≤ ε) {m : ℕ}
    (modu : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, |a - b| ≤ mesh s t m →
      |clip R (prim g b) - clip R (prim g a)| ≤ ε ∧ |Y a - Y b| ≤ ε) :
    defect s t C R Y g m ≤ 4 * ε * mass g t := by
  let B := if mass g t ≤ R then 0 else 4*C
  have pos : 0 ≤ C := (abs_nonneg _).trans (d 0)
  have bpos : 0 ≤ B := by unfold B; split <;> positivity
  let x := node s t m
  have q : |corr R Y g t - corr R Y g s - approx s t R Y g m| ≤
      (4 * ε + B) * mass g t := by
    have a := sum_range_sub (fun k => corr R Y g (node s t m k)) (m+1)
    have b := sum_range_sub (fun k => mass g (node s t m k)) (m+1)
    rw [node_top,node_zero] at a b
    unfold approx
    rw [← a, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (sub_le_self (mass g t) (mass_nn g s)) (by positivity :
        0 ≤ 4*ε+B)))
    rw [← b,mul_sum]
    apply sum_le_sum
    intro k hk
    have pl : 0 ≤ x k := p.trans (node_ge l m k)
    have u : x k ≤ x (k+1) := node_le l m (Nat.le_succ _)
    have z : x (k+1) ≤ t := (node_le l m (Nat.succ_le_of_lt (mem_range.mp hk))).trans_eq
      (node_top _ _ _)
    have j : |x k - x (k+1)| = mesh s t m := by
      rw [abs_of_nonpos (sub_nonpos.mpr u)]
      simp only [x,node,Nat.cast_add,Nat.cast_one]
      ring
    refine gap_bound i c d pl u z r e
      (modu _ ⟨pl,u.trans z⟩ _ ⟨pl.trans u,z⟩ j.le).1 ?_
    intro v hv
    refine (modu _ ⟨pl.trans hv.1.le,hv.2.trans z⟩ _ ⟨pl.trans u,z⟩ ?_).2
    rw [← j,abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr hv.2)]
    linarith [hv.1]
  apply max_le (mul_nonneg (by positivity) (mass_nn g t))
  change _ - B * mass g t ≤ _
  linarith only [q]

theorem defect_le (i : IntegrableOn g (Ioc 0 t)) (c : Continuous Y) (d : ∀ u, |Y u| ≤ C)
    (p : 0 ≤ s) (l : s ≤ t) (r : 0 ≤ R) (m : ℕ) :
    defect s t C R Y g m ≤ 4 * (2 * (C + R)) * mass g t := by
  have pos := (abs_nonneg _).trans (d 0)
  refine defect_bound i c d p l r (by positivity) ?_
  intro a _ b _ _
  exact ⟨(abs_sub _ _).trans (by linarith [clip_le r (prim g b),clip_le r (prim g a)]),
    (abs_sub _ _).trans (by linarith [d a,d b])⟩

theorem defect_lim (i : IntegrableOn g (Ioc 0 t)) (c : Continuous Y) (d : ∀ u, |Y u| ≤ C)
    (p : 0 ≤ s) (l : s ≤ t) (r : 0 ≤ R) :
    Tendsto (defect s t C R Y g) atTop (𝓝 0) := by
  have a : ContinuousOn (prim g) (Icc 0 t) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr i)
  have m : Tendsto (mesh s t) atTop (𝓝 0) := by
    unfold mesh; simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t-s)
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall
    (fun _ => lt_of_lt_of_le hu (le_max_left _ _)),fun u hu => ?_⟩
  have q : 0 ≤ mass g t := mass_nn _ _
  let ε := u / (4 * (mass g t + 1))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨δ,hδ,ad⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous a) ε ep
  obtain ⟨ρ,hρ,yd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (c.continuousOn (s := Icc 0 t))) ε ep
  filter_upwards [m.eventually (gt_mem_nhds (lt_min hδ hρ))] with k hk
  refine lt_of_le_of_lt (defect_bound i c d p l r ep.le ?_) ?_
  · intro x hx y hy xy
    rw [← Real.dist_eq] at xy
    constructor
    · refine (clip_diff _ _ _).trans ?_
      rw [abs_sub_comm,← Real.dist_eq]
      exact (ad _ hx _ hy (xy.trans_lt (lt_min_iff.mp hk).1)).le
    · rw [← Real.dist_eq]
      exact (yd _ hx _ hy (xy.trans_lt (lt_min_iff.mp hk).2)).le
  · have eq : ε * (4 * (mass g t + 1)) = u := div_mul_cancel₀ _ (by positivity)
    linarith

end KacLandau.SDE.Driver
end
