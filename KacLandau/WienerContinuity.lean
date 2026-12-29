import KacLandau.WienerGrid
/-! # Continuity of the nested grid modification -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace KacLandau.Wiener

variable {x : Path} {N T n i j : ℕ}

def Control (x : Path) (T N : ℕ) :=
  ∀ n ≥ N, ∀ i < T*32^n, dist (x (tick n (i+1))) (x (tick n i)) ≤ (1/2:ℝ)^n

theorem chain (h : Control x T N) (hn : N ≤ n)
    (e : i ≤ j) (b : j ≤ T*32^n) :
    dist (x (tick n i)) (x (tick n j)) ≤ (j-i : ℕ) * (1/2:ℝ)^n := by
  refine (dist_le_Ico_sum_dist (fun k => x (tick n k)) e).trans ?_
  have r := Finset.sum_le_sum (s := Finset.Ico i j) (fun k hk =>
    (dist_comm _ _).le.trans (h n hn k ((Finset.mem_Ico.mp hk).2.trans_le b)))
  simpa using r

theorem idx_le {t : ℝ≥0} (ht : (t:ℝ) ≤ T) (n : ℕ) : idx n t ≤ T*32^n := by
  have r := (Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 32^n)).trans
    (mul_le_mul_of_nonneg_right ht (by positivity))
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,idx]
  exact r

theorem mesh (t : ℝ≥0) (n : ℕ) :
    idx n t * 32 ≤ idx (n+1) t ∧ idx (n+1) t ≤ idx n t * 32 + 32 := by
  have a := Nat.floor_le (by positivity : 0 ≤ (t:ℝ) * 32^n)
  have b := Nat.lt_floor_add_one ((t:ℝ)*32^n)
  have c := Nat.floor_le (by positivity : 0 ≤ (t:ℝ)*32^(n+1))
  have d := Nat.lt_floor_add_one ((t:ℝ)*32^(n+1))
  rw [pow_succ] at c d
  have p : (↑(idx n t):ℝ) * 32 < ↑(idx (n+1) t) + (1:ℝ) := by
    unfold idx; rw [pow_succ]; linarith
  have q : (↑(idx (n+1) t):ℝ) < ↑(idx n t) * 32 + (32:ℝ) := by
    unfold idx; rw [pow_succ]; linarith
  exact ⟨Nat.lt_succ_iff.mp (by exact_mod_cast p),le_of_lt (by exact_mod_cast q)⟩

theorem step {t : ℝ≥0} (h : Control x T N) (ht : (t:ℝ) ≤ T) (hn : N ≤ n) :
    dist (sample x n t) (sample x (n+1) t) ≤ 32 * (1/2:ℝ)^(n+1) := by
  have y := chain h (Nat.le_succ_of_le hn) (mesh t n).1 (idx_le ht _)
  have k : tick (n+1) (idx n t * 32) = tick n (idx n t) := by
    unfold tick; push_cast; rw [pow_succ]; field_simp
  rw [k] at y
  exact y.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show idx (n+1) t - idx n t * 32 ≤ 32 by have := (mesh t n).2; omega))
    (by positivity))

theorem bound {t : ℝ≥0} (h : Control x T N) (ht : (t:ℝ) ≤ T) (hn : N ≤ n) :
    dist (sample x n t) (version t x) ≤ 32 * (1/2:ℝ)^n := by
  have e (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      dist (sample x i t) (sample x j t) ≤ 32 * (1/2:ℝ)^i - 32 * (1/2:ℝ)^j := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      refine (dist_triangle _ (sample x j t) _).trans ?_
      have v := step h ht (hi.trans hj)
      rw [pow_succ] at v ⊢
      linarith
  have z : Tendsto (fun k : ℕ => 32 * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 32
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

end KacLandau.Wiener
end
