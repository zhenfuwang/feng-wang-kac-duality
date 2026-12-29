import KacLandau.HierarchyTerminal

/-!
# Lemma 4.4. Passing to the limit at the terminal time

The zeroth cumulant is the mean of the terminal statistic. Positive levels
use the same restricted correlation as in Proposition 2.3. The exact formula
gives convergence uniform in all spatial coordinates, hence also in L².
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy
open Cluster Duality

variable {N k n : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {φ : Velocity → ℝ} {B : ℝ}

/-- The terminal projection on n coordinates. The first clause covers the
empty configuration, where restriction by a left inverse is unavailable. -/
def terminalProjection (μ : Measure Velocity) (k : ℕ) (φ : Velocity → ℝ) :
    (n N : ℕ) → Config n → ℝ
  | 0, N, _ => cumulant μ (terminal (n := N) k φ) ∅ (fun _ => 0)
  | n+1, N, x => correlation (n+1) μ (terminal (n := N) k φ) x

theorem terminalProjection_eq (h : Integrable φ μ) (hk : k ≤ N) (hn : n ≤ N)
    (x : Config n) :
    terminalProjection μ k φ n N x =
      (k.choose n : ℝ) / (N.choose n : ℝ) *
        ((∫ v, φ v ∂μ) ^ (k-n) * ∏ i, (φ (x i) - ∫ v, φ v ∂μ)) := by
  cases n with
  | zero => simp [terminalProjection,cumulant_terminal h hk]
  | succ j =>
    have p := Fin.castLE_injective hn
    simp only [terminalProjection,correlation,dite_eq_left hn,restricted,cumulant_terminal h hk,
      card_image_of_injective _ p,card_univ,Fintype.card_fin,prod_image p.injOn,
      Function.comp_apply,Function.leftInverse_invFun p _]

/-- Weight from Lemma 2.5. -/
def terminalScaled (μ : Measure Velocity) (k : ℕ) (φ : Velocity → ℝ) (n N : ℕ)
    (x : Config n) := √(N.choose n : ℝ) * terminalProjection μ k φ n N x

/-- Constant terminal value in the limiting system. -/
def finalData (μ : Measure Velocity) (k : ℕ) (φ : Velocity → ℝ) (n : ℕ) :=
  if n = 0 then (∫ v, φ v ∂μ)^k else 0

theorem terminalScaled_eq (h : Integrable φ μ) (hk : k ≤ N) (hn : n ≤ N)
    (x : Config n) :
    terminalScaled μ k φ n N x =
      (k.choose n : ℝ) / √(N.choose n : ℝ) *
        ((∫ v, φ v ∂μ) ^ (k-n) * ∏ i, (φ (x i) - ∫ v, φ v ∂μ)) := by
  rw [terminalScaled,terminalProjection_eq h hk hn,← mul_assoc,
    mul_div_assoc',mul_comm (√(N.choose n : ℝ)),mul_div_assoc,Real.sqrt_div_self,← div_eq_mul_inv]

theorem terminalScaled_bound (h : Integrable φ μ) (hk : k ≤ N) (hn : n ≤ N)
    (b : ∀ v, |φ v| ≤ B) (x : Config n) :
    |terminalScaled μ k φ n N x| ≤
      ((k.choose n : ℝ) * (B^(k-n) * (2*B)^n)) / √(N.choose n : ℝ) := by
  have a : |∫ v, φ v ∂μ| ≤ B := by
    have m := norm_integral_le_of_norm_le_const (μ := μ) (f := φ)
      (ae_of_all _ fun v => (Real.norm_eq_abs _).le.trans (b v))
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using m
  have bp : 0 ≤ B := (abs_nonneg _).trans a
  have l (i : Fin n) : |φ (x i) - ∫ v, φ v ∂μ| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (b _) a).trans_eq (two_mul B).symm)
  rw [terminalScaled_eq h hk hn,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (k.choose n : ℝ) / √(N.choose n : ℝ)),abs_mul,abs_pow,abs_prod,
      ← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) a _) ?_
    (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)) (by positivity)
  simpa using prod_le_prod (s := univ) (fun _ _ => abs_nonneg _) (fun i _ => l i)

theorem terminalScaled_memLp (h : Integrable φ μ) (hk : k ≤ N) (hn : n ≤ N)
    (b : ∀ v, |φ v| ≤ B) : MemLp (terminalScaled μ k φ n N) 2 (law n μ) := by
  have m : AEMeasurable (terminalScaled μ k φ n N) (law n μ) := by
    rw [funext (terminalScaled_eq h hk hn)]
    refine AEMeasurable.const_mul (AEMeasurable.const_mul
      (Finset.aemeasurable_fun_prod _ fun i _ => ?_) _) _
    exact (h.aestronglyMeasurable.comp_measurePreserving (mp_eval μ i)).aemeasurable.sub_const _
  refine MemLp.of_bound m.aestronglyMeasurable
    (((k.choose n : ℝ) * (B^(k-n) * (2*B)^n)) / √(N.choose n : ℝ)) (ae_of_all _ fun x => ?_)
  exact (Real.norm_eq_abs _).le.trans (terminalScaled_bound h hk hn b x)

theorem choose_atTop (hn : 0 < n) : Tendsto (fun N : ℕ => (N.choose n : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (m*n)] with N hN hm
  apply Nat.le_of_mul_le_mul_right _ hn
  refine hm.trans ?_
  cases N with
  | zero => omega
  | succ N =>
    cases n with
    | zero => omega
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

/-- Lemma 4.4. Convergence holds along the entire sequence, uniformly on
the n-particle space. No choice of subsequence is necessary here. -/
theorem lemma_4_4 (h : Integrable φ μ) (b : ∀ v, |φ v| ≤ B) (k n : ℕ) :
    TendstoUniformly (terminalScaled μ k φ n)
      (fun _ => finalData μ k φ n) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  by_cases hn : n = 0
  · subst n
    filter_upwards [eventually_ge_atTop k] with N hN x
    simpa [terminalScaled_eq h hN (Nat.zero_le N),finalData] using he
  have g := (Real.tendsto_sqrt_atTop.comp (choose_atTop (Nat.pos_of_ne_zero hn))).const_div_atTop
    ((k.choose n : ℝ) * (B^(k-n) * (2*B)^n))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop n,g.eventually (gt_mem_nhds he)]
    with N hN jN r x
  rw [finalData,ite_eq_right hn,dist_zero_left,Real.norm_eq_abs]
  exact (terminalScaled_bound h hN jN b x).trans_lt r

theorem terminal_l2 (h : Integrable φ μ) (b : ∀ v, |φ v| ≤ B) (k n : ℕ) :
    Tendsto (fun N => ∫ x, (terminalScaled μ k φ n N x - finalData μ k φ n)^2 ∂law n μ)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have d := Real.sqrt_pos.mpr (half_pos he)
  filter_upwards [Metric.tendstoUniformly_iff.mp (lemma_4_4 h b k n) _ d] with N hN
  rw [dist_zero_right]
  have l (x : Config n) :
      ‖(terminalScaled μ k φ n N x - finalData μ k φ n)^2‖ ≤ ε / 2 := by
    have p := hN x
    rw [dist_comm,Real.dist_eq] at p
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) p.le 2).trans_eq
      (Real.sq_sqrt (half_pos he).le)
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ l)).trans_lt ?_
  rw [probReal_univ,mul_one]
  exact half_lt_self he

end KacLandau.Hierarchy
end
