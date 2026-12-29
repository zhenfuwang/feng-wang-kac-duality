import KacLandau.Cluster

/-!
# Binomial weights in Corollary 4.3

The adjacent-level identity for binomial coefficients gives exact squares
of the three factors which change the number of particles. All equalities
are stated on the tail where the indicated levels exist.
-/

noncomputable section
open Filter
open scoped Topology
namespace KacLandau.Hierarchy.Scaling

def weight (N n : ℕ) := √(N.choose n : ℝ)
def remaining (a : ℝ) (N : ℕ) := ((N:ℝ) - a) / N
def lower (n N : ℕ) := (1 / (N:ℝ)) * weight N n / weight N (n-1)
def upper (n N : ℕ) := remaining n N * weight N n / weight N (n+1)
def twoHigher (n N : ℕ) :=
  ((N:ℝ)-n) * ((N:ℝ)-n-1) / N * weight N n / weight N (n+2)

variable {n N : ℕ}

theorem weight_pos (h : n ≤ N) : 0 < weight N n := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos h

theorem adjacent (h : n ≤ N) :
    weight N (n+1)^2 * ((n:ℝ)+1) = weight N n ^2 * ((N:ℝ)-n) := by
  unfold weight
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have q := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq N n)
  push_cast [Nat.cast_sub h] at q
  exact q

theorem lower_sq (h : n+1 ≤ N) :
    lower (n+1) N ^2 = remaining n N * (1 / ((n:ℝ)+1)) / N := by
  have a : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have b := weight_pos (show n ≤ N by omega)
  have c := adjacent (show n ≤ N by omega)
  unfold lower remaining
  rw [Nat.add_sub_cancel,div_pow,mul_pow]
  field_simp
  linarith only [c]

theorem upper_sq (h : n+1 ≤ N) :
    upper n N ^2 = remaining n N * (((n:ℝ)+1)/N) := by
  have a : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have b := weight_pos h
  have c := adjacent (show n ≤ N by omega)
  unfold upper remaining
  rw [div_pow,mul_pow]
  field_simp
  linarith only [congrArg (· * ((N:ℝ)-n)) c]

theorem twoHigher_sq (h : n+2 ≤ N) :
    twoHigher n N ^2 =
      remaining n N * remaining ((n:ℝ)+1) N * (((n:ℝ)+1)*(n+2)) := by
  have a : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have b := weight_pos h
  have c := adjacent (show n ≤ N by omega)
  have d := adjacent (show n+1 ≤ N by omega)
  push_cast at d
  have e : weight N (n+2)^2 * (((n:ℝ)+1)*(n+2)) =
      weight N n^2 * ((N:ℝ)-n) * ((N:ℝ)-n-1) := by
    linarith only [congrArg (· * ((n:ℝ)+1)) d,congrArg (· * ((N:ℝ)-n-1)) c]
  unfold twoHigher remaining
  rw [div_pow,mul_pow]
  field_simp
  linarith only [congrArg (· * (((N:ℝ)-n)*((N:ℝ)-n-1))) e]

theorem remaining_limit (a : ℝ) : Tendsto (remaining a) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop.const_div_atTop a).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have e : (N:ℝ) ≠ 0 := by positivity
  rw [remaining,sub_div,div_self e]

theorem lower_limit (n : ℕ) : Tendsto (lower n) atTop (𝓝 0) := by
  cases n with
  | zero => unfold lower; simpa [weight] using tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  | succ n =>
    have h := (((remaining_limit n).mul_const (1 / ((n:ℝ)+1))).div_atTop
      tendsto_natCast_atTop_atTop).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (n+1)] with N hN
    rw [← lower_sq hN,Real.sqrt_sq (by unfold lower weight; positivity)]

theorem upper_limit (n : ℕ) : Tendsto (upper n) atTop (𝓝 0) := by
  have h := ((remaining_limit n).mul
    (tendsto_natCast_atTop_atTop.const_div_atTop ((n:ℝ)+1))).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (n+1)] with N hN
  have e : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  rw [← upper_sq hN,Real.sqrt_sq]
  unfold upper remaining weight
  exact div_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr e) (by positivity))
      (by positivity)) (by positivity)

theorem twoHigher_limit (n : ℕ) :
    Tendsto (twoHigher n) atTop (𝓝 (√(((n:ℝ)+1)*(n+2)))) := by
  have h := (((remaining_limit n).mul (remaining_limit ((n:ℝ)+1))).mul_const
    (((n:ℝ)+1)*(n+2))).sqrt
  rw [one_mul,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (n+2)] with N hN
  have e : (n:ℝ)+2 ≤ N := by exact_mod_cast hN
  rw [← twoHigher_sq hN,Real.sqrt_sq]
  unfold twoHigher weight
  exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith))
    (by positivity)) (by positivity)) (by positivity)

end KacLandau.Hierarchy.Scaling
end
