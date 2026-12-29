import KacLandau.WienerMoments
/-! # Simultaneous increment bounds on nested grids -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Topology
namespace KacLandau.Wiener

def tick (n i : ℕ) : ℝ≥0 := i / 32^n
def idx (n : ℕ) (t : ℝ≥0) := ⌊(t:ℝ) * 32^n⌋₊
def sample (x : Path) (n : ℕ) (t : ℝ≥0) := x (tick n (idx n t))
def version (t : ℝ≥0) (x : Path) := limUnder atTop (fun n => sample x n t)

theorem tick_dist (n i : ℕ) :
    dist ((tick n (i+1)):ℝ) ((tick n i):ℝ) = (1/32:ℝ)^n := by
  rw [Real.dist_eq]
  simp only [tick,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,one_div,inv_pow]
  rw [abs_of_nonneg (by positivity)]

theorem good (T : ℕ) : ∀ᵐ x ∂law, ∀ᶠ n in atTop, ∀ i < T*32^n,
    dist (x (tick n (i+1))) (x (tick n i)) ≤ (1/2:ℝ)^n := by
  let S (n i : ℕ) (x : Path) := ‖x (tick n (i+1)) - x (tick n i)‖^4
  let F (n) (x) := ∑ i ∈ range (T*32^n), S n i x
  have k (n i) : Integrable (S n i) law := (increment _ _).1
  have e (n i) : (∫ x, S n i x ∂law) = ((1/32:ℝ)^n)^2 * fourth := by
    unfold S
    rw [(increment _ _).2,tick_dist]
  have z (n i x) : 0 ≤ S n i x := by unfold S; positivity
  have f (n) : (∫ x, F n x ∂law) ≤ (T*fourth) * (1/32:ℝ)^n := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => k n i)]
    simp only [e,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by rw [one_div,inv_pow]; field_simp)
  filter_upwards [eventually_small (fun n x => sum_nonneg fun i _ => z n i x)
    (fun n => integrable_finsetSum _ fun i _ => k n i) f] with x hx
  filter_upwards [hx] with n hn
  intro i hi
  have y := (single_le_sum (f := fun i => S n i x) (fun j _ => z n j x) (mem_range.mpr hi)).trans hn.le
  rw [dist_eq_norm_sub]
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) y

theorem sampled (t : ℝ≥0) : coordinate t =ᵐ[law] version t := by
  have f (n) : (∫ x, ‖x (tick n (idx n t)) - x t‖^4 ∂law) ≤ fourth * (1/32:ℝ)^n := by
    rw [(increment _ _).2,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun x => by positivity)
    have e : dist ((tick n (idx n t)):ℝ) (t:ℝ) ≤ (1/32:ℝ)^n := by
      rw [Real.dist_eq,abs_sub_comm]
      simp only [tick,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,NNReal.coe_natCast,
        idx,one_div,inv_pow]
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
        (Nat.floor_le (by positivity))))]
      field_simp
      linarith [Nat.lt_floor_add_one ((t:ℝ) * 32^n)]
    exact (pow_le_of_le_one (dist_nonneg) (e.trans (pow_le_one₀ (by norm_num) (by norm_num)))
      (by decide : (2:ℕ) ≠ 0)).trans e
  filter_upwards [eventually_small (fun _ _ => by positivity)
    (fun n => (increment _ _).1) f] with x hx
  have a : Tendsto (fun n => sample x n t) atTop (𝓝 (x t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [hx] with n hn
    rw [dist_eq_norm_sub]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hn.le
  exact a.limUnder_eq.symm

end KacLandau.Wiener
end
