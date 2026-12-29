import KacLandau.SDEApprox

/-! # A scalar continuity criterion on the finer grids needed for a 6/5 time exponent -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Topology
namespace KacLandau.SDE.GridLimit

abbrev Path := ℝ≥0 → ℝ

theorem eventually_small {Ω : Type*} [MeasurableSpace Ω] {law : Measure Ω} [IsProbabilityMeasure law] {f : ℕ → Ω → ℝ} {C : ℝ}
    (p : ∀ n x, 0 ≤ f n x) (i : ∀ n, Integrable (f n) law)
    (b : ∀ n, (∫ x, f n x ∂law) ≤ C * (1/32:ℝ)^n) :
    ∀ᵐ x ∂law, ∀ᶠ n in atTop, f n x < ((1/2:ℝ)^n)^4 := by
  let S (n : ℕ) := {x | ((1/2:ℝ)^n)^4 ≤ f n x}
  have a (n) : law.real (S n) ≤ C * (1/2:ℝ)^n := by
    apply le_of_mul_le_mul_left _ (show 0 < ((1/2:ℝ)^n)^4 by positivity)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (p n)) (i n) _).trans
      ((b n).trans_eq ?_)
    rw [← pow_mul,mul_comm n 4,pow_mul,mul_left_comm,← mul_pow]
    norm_num
  have j := Summable.of_nonneg_of_le (fun n => measureReal_nonneg (μ := law) (s := S n)) a
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left C)
  have k : (∑' n, law (S n)) ≠ ∞ := by
    have y := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg (μ := law) (s := S n)) j
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at y
    rw [← y]
    exact ENNReal.ofReal_ne_top
  exact (ae_eventually_notMem k).mono fun _ hx => hx.mono fun _ h => not_le.mp h

def tick (n i : ℕ) : ℝ≥0 := i / 33554432^n
def idx (n : ℕ) (t : ℝ≥0) := ⌊(t:ℝ) * 33554432^n⌋₊
def sample (x : Path) (n : ℕ) (t : ℝ≥0) := x (tick n (idx n t))
def version (t : ℝ≥0) (x : Path) := limUnder atTop (fun n => sample x n t)

theorem tick_dist (n i : ℕ) :
    dist ((tick n (i+1)):ℝ) ((tick n i):ℝ) = (1/33554432:ℝ)^n := by
  rw [Real.dist_eq]
  simp only [tick,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,one_div,inv_pow]
  rw [abs_of_nonneg (by positivity)]

variable {x : Path} {N T n i j : ℕ}

def Control (x : Path) (T N : ℕ) :=
  ∀ n ≥ N, ∀ i < T*33554432^n, dist (x (tick n (i+1))) (x (tick n i)) ≤ (1/2:ℝ)^n

theorem chain (h : Control x T N) (hn : N ≤ n)
    (e : i ≤ j) (b : j ≤ T*33554432^n) :
    dist (x (tick n i)) (x (tick n j)) ≤ (j-i : ℕ) * (1/2:ℝ)^n := by
  refine (dist_le_Ico_sum_dist (fun k => x (tick n k)) e).trans ?_
  have r := Finset.sum_le_sum (s := Finset.Ico i j) (fun k hk =>
    (dist_comm _ _).le.trans (h n hn k ((Finset.mem_Ico.mp hk).2.trans_le b)))
  simpa using r

theorem idx_le {t : ℝ≥0} (ht : (t:ℝ) ≤ T) (n : ℕ) : idx n t ≤ T*33554432^n := by
  have r := (Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 33554432^n)).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,idx]
  exact r

theorem mesh (t : ℝ≥0) (n : ℕ) :
    idx n t * 33554432 ≤ idx (n+1) t ∧ idx (n+1) t ≤ idx n t * 33554432 + 33554432 := by
  have a := Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 33554432^n)
  have b := Nat.lt_floor_add_one ((t:ℝ)*33554432^n)
  have c := Nat.floor_le (by positivity : 0 ≤ (t:ℝ)*33554432^(n+1))
  have d := Nat.lt_floor_add_one ((t:ℝ)*33554432^(n+1))
  rw [pow_succ] at c d
  have p : (↑(idx n t):ℝ) * 33554432 < ↑(idx (n+1) t) + (1:ℝ) := by
    unfold idx; rw [pow_succ]; linarith
  have q : (↑(idx (n+1) t):ℝ) < ↑(idx n t) * 33554432 + (33554432:ℝ) := by
    unfold idx; rw [pow_succ]; linarith
  exact ⟨Nat.lt_succ_iff.mp (by exact_mod_cast p),le_of_lt (by exact_mod_cast q)⟩

theorem step {t : ℝ≥0} (h : Control x T N) (ht : (t:ℝ) ≤ T) (hn : N ≤ n) :
    dist (sample x n t) (sample x (n+1) t) ≤ 33554432 * (1/2:ℝ)^(n+1) := by
  have y := chain h (Nat.le_succ_of_le hn) (mesh t n).1 (idx_le ht _)
  have k : tick (n+1) (idx n t * 33554432) = tick n (idx n t) := by
    unfold tick; push_cast; rw [pow_succ]; field_simp
  rw [k] at y
  exact y.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show idx (n+1) t - idx n t * 33554432 ≤ 33554432 by have := (mesh t n).2; omega))
    (by positivity))

theorem bound {t : ℝ≥0} (h : Control x T N) (ht : (t:ℝ) ≤ T) (hn : N ≤ n) :
    dist (sample x n t) (version t x) ≤ 33554432 * (1/2:ℝ)^n := by
  have e (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      dist (sample x i t) (sample x j t) ≤ 33554432 * (1/2:ℝ)^i - 33554432 * (1/2:ℝ)^j := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      refine (dist_triangle _ (sample x j t) _).trans ?_
      have v := step h ht (hi.trans hj)
      rw [pow_succ] at v ⊢
      linarith
  have z : Tendsto (fun k : ℕ => 33554432 * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 33554432
  have c : CauchySeq (fun j => sample x j t) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨i,hi,ri⟩ := ((eventually_ge_atTop N).and (z.eventually (gt_mem_nhds he))).exists
    refine ⟨i,fun j hj => ?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt ((e i j hi hj).trans (sub_le_self _ (by positivity))) ri
  have l := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete c)
  refine le_of_tendsto (tendsto_const_nhds.dist l) ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  exact (e n j hn hj).trans (sub_le_self _ (by positivity))

private theorem nearby {s t : ℝ≥0} {n : ℕ} (a : s ≤ t) (b : dist s t < (1/33554432:ℝ)^n) :
    idx n s ≤ idx n t ∧ idx n t - idx n s ≤ 1 := by
  have y : (s:ℝ) ≤ t := a
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right y (by positivity)),?_⟩
  rw [dist_comm,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr y),one_div,inv_pow,
    ← one_div,lt_div_iff₀ (by positivity)] at b
  have z : (idx n t:ℝ) < (idx n s:ℝ) + 2 := by
    unfold idx
    linarith [Nat.floor_le (by positivity : 0 ≤ (t:ℝ)*33554432^n),Nat.lt_floor_add_one ((s:ℝ)*33554432^n)]
  have : idx n t < idx n s + 2 := by exact_mod_cast z
  omega


variable {Ω : Type*} [MeasurableSpace Ω] {law : Measure Ω} [IsProbabilityMeasure law]
  {X : Ω → Path} {fourth : ℝ}
  (increment : ∀ (s t : ℝ≥0) (n : ℕ), dist (s:ℝ) (t:ℝ) ≤ (1/33554432:ℝ)^n →
    Integrable (fun x => ‖X x s - X x t‖^4) law ∧
    (∫ x, ‖X x s - X x t‖^4 ∂law) ≤ dist (s:ℝ) (t:ℝ) * (1/32:ℝ)^n * fourth)
  (nn : 0 ≤ fourth)
include increment

theorem good (T : ℕ) : ∀ᵐ x ∂law, ∀ᶠ n in atTop, ∀ i < T*33554432^n,
    dist (X x (tick n (i+1))) (X x (tick n i)) ≤ (1/2:ℝ)^n := by
  let S (n i : ℕ) (x : Ω) := ‖X x (tick n (i+1)) - X x (tick n i)‖^4
  let F (n) (x) := ∑ i ∈ range (T*33554432^n), S n i x
  have k (n i) : Integrable (S n i) law := (increment _ _ _ (tick_dist n i).le).1
  have e (n i) : (∫ x, S n i x ∂law) ≤ dist ((tick n (i+1)):ℝ) ((tick n i):ℝ) * (1/32:ℝ)^n * fourth := by
    unfold S
    exact (increment _ _ _ (tick_dist n i).le).2
  have z (n i x) : 0 ≤ S n i x := by unfold S; positivity
  have f (n : ℕ) : (∫ x, F n x ∂law) ≤ (T*fourth) * (1/32:ℝ)^n := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => k n i)]
    refine (sum_le_sum (fun i _ => e n i)).trans ?_
    simp only [tick_dist,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by rw [one_div,inv_pow]; field_simp)
  filter_upwards [eventually_small (fun n x => sum_nonneg fun i _ => z n i x)
    (fun n => integrable_finsetSum _ fun i _ => k n i) f] with x hx
  filter_upwards [hx] with n hn
  intro i hi
  have y := (single_le_sum (f := fun i => S n i x) (fun j _ => z n j x) (mem_range.mpr hi)).trans hn.le
  rw [dist_eq_norm_sub]
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) y

include nn in
theorem sampled (t : ℝ≥0) : (fun x => X x t) =ᵐ[law] (fun x => version t (X x)) := by
  have e (n : ℕ) : dist ((tick n (idx n t)):ℝ) (t:ℝ) ≤ (1/33554432:ℝ)^n := by
      rw [Real.dist_eq,abs_sub_comm]
      simp only [tick,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,
        idx,one_div,inv_pow]
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
        (Nat.floor_le (by positivity))))]
      field_simp
      linarith [Nat.lt_floor_add_one ((t:ℝ) * 33554432^n)]
  have f (n : ℕ) : (∫ x, ‖X x (tick n (idx n t)) - X x t‖^4 ∂law) ≤ fourth * (1/32:ℝ)^n := by
    refine (increment _ _ _ (e n)).2.trans ?_
    rw [mul_comm fourth]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
      ((e n).trans (pow_le_one₀ (by norm_num) (by norm_num)))) nn
  filter_upwards [eventually_small (fun _ _ => by positivity)
    (fun n => (increment _ _ _ (e n)).1) f] with x hx
  have a : Tendsto (fun n => sample (X x) n t) atTop (𝓝 (X x t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [hx] with n hn
    rw [dist_eq_norm_sub]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hn.le
  exact a.limUnder_eq.symm

theorem continuous_version : ∀ᵐ x ∂law, Continuous (fun t => version t (X x)) := by
  filter_upwards [ae_all_iff.mpr (good increment)] with x hx
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨T,hT⟩ := exists_nat_gt ((t:ℝ)+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx T)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have z : Tendsto (fun n : ℕ => 67108865 * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 67108865
  obtain ⟨n,hn,en⟩ := ((eventually_ge_atTop N).and (z.eventually (gt_mem_nhds hε))).exists
  refine ⟨(1/33554432:ℝ)^n,by positivity,?_⟩
  intro s hs
  have st : (s:ℝ) ≤ T := by
    have u := hs.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    rw [NNReal.dist_eq] at u
    linarith [(abs_lt.mp u).2]
  have tt : (t:ℝ) ≤ T := by linarith
  have e (a b : ℝ≥0) (ab : a ≤ b) (hb : (b:ℝ) ≤ T) (r : dist a b < (1/33554432:ℝ)^n) :
      dist (sample (X x) n a) (sample (X x) n b) ≤ (1/2:ℝ)^n := by
    obtain ⟨i,j⟩ := nearby ab r
    exact (chain (x := X x) (T := T) hN hn i (idx_le hb n)).trans
      (mul_le_of_le_one_left (by positivity) (by exact_mod_cast j))
  have v : dist (sample (X x) n s) (sample (X x) n t) ≤ (1/2:ℝ)^n := by
    rcases le_total s t with a|a
    · exact e s t a tt hs
    rw [dist_comm]
    exact e t s a st ((dist_comm t s).trans_lt hs)
  refine lt_of_le_of_lt (dist_triangle4 _ (sample (X x) n s) (sample (X x) n t) _) ?_
  rw [dist_comm (version s (X x))]
  linarith [bound (x := X x) hN st hn,bound (x := X x) hN tt hn]

end KacLandau.SDE.GridLimit
end
