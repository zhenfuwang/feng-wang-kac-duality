import KacLandau.Directed

/-!
# Section 4. Uniqueness for the energy hierarchy

Use the squared norms, so that the argument never divides by a correlation
norm at one of its zeros. The characteristics act on the individual
coefficients of the power series. A threshold on the weighted coefficients
propagates forward in time if the coefficient two levels above stays below
it. The uniform bound supplies this latter estimate at all sufficiently
high levels. Descending induction replaces termwise differentiation of
an infinite series and permits a merely integrable time coefficient.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy

variable {T M a b : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ → ℝ}

private theorem power_increment {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hxy : x ≤ y)
    (k : ℕ) : k * x^k * (y-x) ≤ y^k - x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (pow_nonneg hx k)) (sub_nonneg.mpr hxy)
    have q := mul_le_mul_of_nonneg_left ih hx
    have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (sub_nonneg.mpr hxy)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [p,q,r]

/-- Step on one characteristic. The shift by two in the exponent also
handles the zeroth and first equations. -/
private theorem weighted_step {x y u v d : ℝ} (k : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hd : 0 ≤ d) (hy : y - x = 32 * d) (hp : 0 < u) (hv : u / 2 ≤ v)
    (h : u ≤ v + 4 * (k : ℝ) * (4*u) * d) :
    x^k * u ≤ y^k * v := by
  have r := power_increment hx hu (show x ≤ y by linarith) k
  rw [hy] at r
  have s := mul_le_mul_of_nonneg_left hv (show 0 ≤ (k:ℝ) * x^k * (32*d) by positivity)
  linarith only [s, mul_le_mul_of_nonneg_right r (show 0 ≤ v by linarith),
    mul_le_mul_of_nonneg_left h (pow_nonneg hx k)]

/-- An integrated upper bound over each interval on which the two relevant
energies are at most K. L is the primitive of the nonnegative coefficient. -/
def IncrementBound (T : ℝ) (E : ℕ → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x y K : ℝ), 0 ≤ x → x ≤ y → y ≤ T →
    (∀ t ∈ Icc x y, E n t ≤ K ∧ E (n+2) t ≤ K) →
    E n x ≤ E n y + 4 * ((n+2 : ℕ) : ℝ) * K * (L y - L x)

private theorem descend {r : ℝ → ℝ} {A : ℝ} (hp : 0 < A)
    (ha : 0 ≤ a) (hb : b ≤ T)
    (hc : ∀ n, ContinuousOn (E n) (Icc 0 T)) (hf : ∀ n, E n b = 0)
    (hm : MonotoneOn L (Icc 0 T)) (hi : IncrementBound T E L)
    (cr : ContinuousOn r (Icc a b)) (br : ∀ t ∈ Icc a b, r t ∈ Icc (1/2) (3/4))
    (dr : ∀ x y, r y - r x = 32 * (L y - L x))
    (n : ℕ) (ih : ∀ t ∈ Icc a b, r t ^ (n+2+2) * E (n+2) t ≤ A) :
    ∀ t ∈ Icc a b, r t ^ (n+2) * E n t ≤ A := by
  intro t ht
  let S := {z | A ≤ r z ^ (n+2) * E n z}
  have sub := Icc_subset_Icc ha hb
  have cl : IsClosed (S ∩ Icc t b) := by
    have cv := ((cr.pow (n+2)).mul ((hc n).mono sub)).mono (Icc_subset_Icc ht.1 le_rfl)
    rw [inter_comm]
    exact cv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  by_contra! bad
  suffices b ∈ S by
    have e : A ≤ r b ^ (n+2) * E n b := this
    rw [hf, mul_zero] at e
    exact hp.not_ge e
  refine cl.mem_of_ge_of_forall_exists_gt bad.le ht.2 ?_
  rintro x ⟨(hA : A ≤ _),htx,hxb⟩
  have hx : x ∈ Icc a b := ⟨ht.1.trans htx,hxb.le⟩
  have hr := br x hx
  have rp : 0 < r x := lt_of_lt_of_le (by norm_num) hr.1
  have ep : 0 < E n x :=
    pos_of_mul_pos_right (hp.trans_le hA) (pow_nonneg rp.le _)
  have near : ContinuousWithinAt (E n) (Ioi x) x :=
    ((hc n).mono (show Icc x b ⊆ Icc 0 T from Icc_subset_Icc (sub hx).1 hb) x
      (left_mem_Icc.mpr hxb.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hxb)
  have w : E n ⁻¹' Ioo (E n x / 2) (4 * E n x) ∈ 𝓝[>] x :=
    near.preimage_mem_nhdsWithin (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨u,hxu,hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hxb).mp w
  obtain ⟨y,hxy,hy⟩ := exists_between (lt_min hxu hxb)
  have hyb := (lt_min_iff.mp hy).2.le
  have small (s) (hs : s ∈ Icc x y) : E n x / 2 ≤ E n s ∧ E n s ≤ 4 * E n x := by
    rcases hs.1.eq_or_lt with e|e
    · subst s
      constructor <;> linarith
    have k : E n s ∈ Ioo (E n x / 2) (4 * E n x) :=
      hu ⟨e,hs.2.trans_lt (lt_min_iff.mp hy).1⟩
    exact ⟨k.1.le,k.2.le⟩
  have upper (s) (hs : s ∈ Icc x y) : E (n+2) s ≤ 4 * E n x := by
    have j : s ∈ Icc a b := ⟨hx.1.trans hs.1,hs.2.trans hyb⟩
    have rs : r x ≤ r s := by
      have t' := hm (sub hx) (sub j) hs.1
      linarith only [t',dr x s]
    have q := pow_le_pow_left₀ rp.le rs (n+2)
    have g : 1 ≤ r s ^ 2 * 4 := by nlinarith [(br s j).1]
    apply le_of_mul_le_mul_left _ (pow_pos (rp.trans_le rs) (n+2+2))
    refine (ih s j).trans (hA.trans ?_)
    rw [pow_add (r s) (n+2) 2]
    linarith only [mul_le_mul_of_nonneg_right q ep.le,
      mul_le_mul_of_nonneg_left g (mul_nonneg (pow_nonneg (rp.trans_le rs).le (n+2)) ep.le)]
  have hxy' := hi n x y (4 * E n x) (sub hx).1 hxy.le (hyb.trans hb)
    (fun s hs => ⟨(small s hs).2,upper s hs⟩)
  refine ⟨y,hA.trans ?_,hxy,hyb⟩
  exact weighted_step _ rp.le (hr.2.trans (by norm_num))
    (sub_nonneg.mpr (hm (sub hx) (sub ⟨hx.1.trans hxy.le,hyb⟩) hxy.le))
    (dr x y) ep (small y (right_mem_Icc.mpr hxy.le)).1 hxy'

private theorem short_interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hc : ∀ n, ContinuousOn (E n) (Icc 0 T)) (hf : ∀ n, E n b = 0)
    (he : ∀ n, ∀ t ∈ Icc 0 T, E n t ∈ Icc 0 M)
    (cl : ContinuousOn L (Icc 0 T)) (hm : MonotoneOn L (Icc 0 T))
    (hi : IncrementBound T E L) (hs : L b - L a ≤ 1/128) :
    ∀ n, E n a = 0 := by
  let r (x : ℝ) := 1/2 + 32 * (L x - L a)
  have sub := Icc_subset_Icc ha hb
  have ca : a ∈ Icc 0 T := ⟨ha,hab.trans hb⟩
  have cb : b ∈ Icc 0 T := ⟨ha.trans hab,hb⟩
  have cr : ContinuousOn r (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul ((cl.mono sub).sub continuousOn_const))
  have br (t) (ht : t ∈ Icc a b) : r t ∈ Icc (1/2) (3/4) := by
    unfold r
    constructor <;> linarith only [hs,hm ca (sub ht) ht.1,hm (sub ht) cb ht.2]
  have dr (x y) : r y - r x = 32 * (L y - L x) := by unfold r; ring
  intro n
  apply le_antisymm _ (he n a ca).1
  by_contra! hp
  let A := r a ^ (n+2) * E n a / 2
  have ra : 0 < r a := lt_of_lt_of_le (by norm_num) (br a (left_mem_Icc.mpr hab)).1
  have ap : 0 < A := half_pos (mul_pos (pow_pos ra _) hp)
  have m : 0 ≤ M := (he n a ca).1.trans (he n a ca).2
  have l : Tendsto (fun k : ℕ => (3/4:ℝ)^k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).mul_const M
  obtain ⟨N,hN⟩ := eventually_atTop.1 (l.eventually (gt_mem_nhds ap))
  let P (k : ℕ) := ∀ j ≥ k, ∀ t ∈ Icc a b, r t ^ (j+2) * E j t ≤ A
  have base : P N := by
    intro j hj t ht
    have pos := (show (0:ℝ) ≤ 1/2 by norm_num).trans (br t ht).1
    exact (mul_le_mul (pow_le_pow_left₀ pos (br t ht).2 _) (he j t (sub ht)).2
      (he j t (sub ht)).1 (by positivity)).trans (hN (j+2) (by omega)).le
  have all : P 0 := by
    refine Nat.decreasingInduction' (P := P) ?_ (Nat.zero_le N) base
    intro k _ _ ih j hj
    rcases hj.eq_or_lt with e|e
    · subst j
      exact descend ap ha hb hc hf hm hi cr br dr k (ih (k+2) (by omega))
    exact ih j e
  have p := all n (Nat.zero_le _) a (left_mem_Icc.mpr hab)
  unfold A at p ap
  linarith only [p,ap]

/-- The local conclusion for a short characteristic extends over the entire
interval by continuous induction, using only continuity of the primitive. -/
theorem unique_of_increment (hc : ∀ n, ContinuousOn (E n) (Icc 0 T))
    (hf : ∀ n, E n T = 0) (he : ∀ n, ∀ t ∈ Icc 0 T, E n t ∈ Icc 0 M)
    (cl : ContinuousOn L (Icc 0 T)) (hm : MonotoneOn L (Icc 0 T))
    (hi : IncrementBound T E L) : ∀ t ∈ Icc 0 T, ∀ n, E n t = 0 := by
  let S := ⋂ n, E n ⁻¹' ({0} : Set ℝ)
  have closed : IsClosed (S ∩ Icc 0 T) := by
    unfold S
    rw [inter_comm,inter_iInter]
    exact isClosed_iInter fun n => (hc n).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have h : Icc 0 T ⊆ S := by
    refine closed.Icc_subset_of_forall_exists_lt (mem_iInter.mpr hf) ?_
    rintro b ⟨e,hb,hT⟩ y hy
    have c : ContinuousWithinAt L (Iio b) b :=
      ((cl.mono (Icc_subset_Icc le_rfl hT)) b (right_mem_Icc.mpr hb.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT hb)
    have q : L ⁻¹' Ioi (L b - 1/128) ∈ 𝓝[<] b :=
      c.preimage_mem_nhdsWithin (Ioi_mem_nhds (by linarith))
    obtain ⟨u,hu,sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb).mp q
    obtain ⟨a,ha,hab⟩ := exists_between (max_lt (max_lt hb hy) hu)
    obtain ⟨ga,ua⟩ := max_lt_iff.mp ha
    have d : L b - 1/128 < L a := sub (show a ∈ Ioo u b from ⟨ua,hab⟩)
    refine ⟨a,mem_iInter.mpr ?_,(max_lt_iff.mp ga).2.le,hab⟩
    exact short_interval (max_lt_iff.mp ga).1.le hab.le hT hc (fun n => mem_iInter.mp e n)
      he cl hm hi (by linarith)
  exact fun _ ht n => mem_iInter.mp (h ht) n

/-- The integrated energy inequality obtained from the last two terms of
the limiting hierarchy by Young's inequality. The energies are squared
weighted L² norms. -/
def EnergyInequality (T : ℝ) (E : ℕ → ℝ → ℝ) (Λ : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ T →
    E n x ≤ E n y + ∫ t in Ioc x y, Λ t *
      ((3*n+2) * E n t + (n+2) * E (n+2) t)

/-- Uniqueness of the zero-terminal-data energy hierarchy with an L¹ time
coefficient Λ. In particular, the coefficient need not be continuous at
the initial time. -/
theorem energy_uniqueness {Λ : ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (E n) (Icc 0 T)) (hf : ∀ n, E n T = 0)
    (he : ∀ n, ∀ t ∈ Icc 0 T, E n t ∈ Icc 0 M)
    (hp : ∀ t ∈ Ioc 0 T, 0 ≤ Λ t) (hl : IntegrableOn Λ (Ioc 0 T))
    (hi : EnergyInequality T E Λ) : ∀ t ∈ Icc 0 T, ∀ n, E n t = 0 := by
  let L (x : ℝ) := ∫ t in Ioc 0 x, Λ t
  have cl : ContinuousOn L (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr hl)
  have gap (x y) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      L y - L x = ∫ t in Ioc x y, Λ t := by
    have s := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hl.mono_set (Ioc_subset_Ioc le_rfl (hxy.trans hy))) (hl.mono_set (Ioc_subset_Ioc hx hy))
    rw [Ioc_union_Ioc_eq_Ioc hx hxy] at s
    unfold L
    rw [s,add_sub_cancel_left]
  have hm : MonotoneOn L (Icc 0 T) := by
    intro x hx y hy hxy
    rw [← sub_nonneg,gap x y hx.1 hxy hy.2]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht => hp t (Ioc_subset_Ioc hx.1 hy.2 ht)
  refine unique_of_increment hc hf he cl hm ?_
  intro n x y K hx hxy hy e
  rw [gap x y hx hxy hy, mul_comm _ (∫ t in Ioc x y, Λ t), ← integral_mul_const]
  have i := hl.mono_set (Ioc_subset_Ioc hx hy)
  have c : ContinuousOn (fun t => (3*n+2:ℝ) * E n t + (n+2:ℝ) * E (n+2) t)
      (Icc 0 T) := (continuousOn_const.mul (hc n)).add (continuousOn_const.mul (hc _))
  have f := i.mul_continuousOn_of_subset c measurableSet_Ioc isCompact_Icc
    ((Ioc_subset_Ioc hx hy).trans Ioc_subset_Icc_self)
  refine (hi n x y hx hxy hy).trans (add_le_add_right
    (setIntegral_mono_on f (i.mul_const _) measurableSet_Ioc ?_) _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hp t (Ioc_subset_Ioc hx hy ht))
  have u := e t (Ioc_subset_Icc_self ht)
  have k := (he n t (Icc_subset_Icc hx hy (Ioc_subset_Icc_self ht))).1.trans u.1
  push_cast
  linarith only [k,mul_le_mul_of_nonneg_left u.1 (show (0:ℝ) ≤ 3*n+2 by positivity),
    mul_le_mul_of_nonneg_left u.2 (show (0:ℝ) ≤ n+2 by positivity)]

end KacLandau.Hierarchy
end
