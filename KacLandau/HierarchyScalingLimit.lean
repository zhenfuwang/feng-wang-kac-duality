import KacLandau.HierarchyScaling

/-!
# From Lemma 4.2 to Corollary 4.3 on convergent scalar tests

A component of a test vector includes its sum over labels, the collision
operator or kernel, and all spatial and temporal integrations. Coefficients
are kept outside. The two terms in T₁ with one label removed are combined.
The last terms of T₃ and T₄ use unordered pairs as in the paper.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Scaling

/-- Groups of terms in display order in the four lines of Lemma 4.2. -/
inductive Term
  | innerSame | innerDrop
  | external | outerReplace | outerExchange | externalDrop | outerSelf | diagonalDrop
  | pairUpTwo | pairUp | kernelSame
  | scoreUp | singleSame | scoreDrop
  deriving DecidableEq

open Term

def terms : Finset Term :=
  {innerSame,innerDrop,external,outerReplace,outerExchange,externalDrop,outerSelf,diagonalDrop,
    pairUpTwo,pairUp,kernelSame,scoreUp,singleSame,scoreDrop}

theorem all_terms (i : Term) : i ∈ terms := by cases i <;> decide

/-- Number of coordinates in the correlation inside each term. At zero
the sums over deleted labels are empty. -/
def level (n : ℕ) : Term → ℕ
  | innerDrop | externalDrop | diagonalDrop | scoreDrop => n-1
  | external | pairUp | scoreUp => n+1
  | pairUpTwo => n+2
  | _ => n

/-- Actual coefficients for the unnormalized correlations. -/
def coefficient (n N : ℕ) : Term → ℝ
  | innerSame | innerDrop => -1 / (2 * (N:ℝ))
  | external | outerExchange | outerSelf => -((N:ℝ)-n) / N
  | outerReplace | externalDrop | diagonalDrop => 1 / (N:ℝ)
  | pairUpTwo => ((N:ℝ)-n) * ((N:ℝ)-n-1) / N
  | pairUp => -2 * ((N:ℝ)-n) / N
  | kernelSame => 2 / (N:ℝ)
  | scoreUp => ((n:ℝ)+1) * ((N:ℝ)-n) / N
  | singleSame => ((N:ℝ)-2*n) / N
  | scoreDrop => -2 / (N:ℝ)

/-- Each level of the input vector carries its own binomial weight. -/
def rescale (n N : ℕ) (u : Term → ℝ) (i : Term) := weight N (level n i) * u i

def normalized (n N : ℕ) (i : Term) :=
  coefficient n N i * weight N n / weight N (level n i)

def limitCoefficient (n : ℕ) : Term → ℝ
  | outerExchange | outerSelf => -1
  | pairUpTwo => √(((n:ℝ)+1)*(n+2))
  | singleSame => 1
  | _ => 0

def tested (n N : ℕ) (u : Term → ℝ) := ∑ i ∈ terms, coefficient n N i * u i

theorem rescale_tested {n N : ℕ} (h : n+2 ≤ N) (u : Term → ℝ) :
    weight N n * tested n N u = ∑ i ∈ terms, normalized n N i * rescale n N u i := by
  unfold tested
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have b := weight_pos (N := N) (n := level n i) (by cases i <;> simp [level] <;> omega)
  rw [normalized,rescale,← mul_assoc _ (weight N (level n i)),div_mul_cancel₀ _ b.ne']
  ring

theorem coefficient_limit (n : ℕ) (i : Term) :
    Tendsto (fun N => normalized n N i) atTop (𝓝 (limitCoefficient n i)) := by
  have inv := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have eq (j : Term) (hj : level n j = n) :
      (fun N => normalized n N j) =ᶠ[atTop] fun N => coefficient n N j := by
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [normalized,hj,mul_div_cancel_right₀ _ (weight_pos hN).ne']
  cases i with
  | innerSame =>
    refine Tendsto.congr' (eq innerSame rfl).symm ?_
    have h := inv.const_mul (-1/2)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [coefficient]; ring
  | innerDrop =>
    have h := (lower_limit n).const_mul (-1/2)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [normalized,coefficient,level,lower]; ring
  | external =>
    have h := (upper_limit n).neg
    rw [neg_zero] at h
    exact h.congr fun N => by simp only [normalized,coefficient,level,upper,remaining]; ring
  | outerReplace => exact inv.congr' (eq outerReplace rfl).symm
  | outerExchange | outerSelf =>
    refine Tendsto.congr' (eq _ rfl).symm ?_
    exact (remaining_limit n).neg.congr fun N => by simp only [coefficient,remaining]; ring
  | externalDrop | diagonalDrop => exact lower_limit n
  | pairUpTwo => exact twoHigher_limit n
  | pairUp =>
    have h := (upper_limit n).const_mul (-2)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [normalized,coefficient,level,upper,remaining]; ring
  | kernelSame => exact (tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ)).congr' (eq kernelSame rfl).symm
  | scoreUp =>
    have h := (upper_limit n).const_mul ((n:ℝ)+1)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [normalized,coefficient,level,upper,remaining]; ring
  | singleSame => exact (remaining_limit (2*n)).congr' (eq singleSame rfl).symm
  | scoreDrop =>
    have h := (lower_limit n).const_mul (-2)
    rw [mul_zero] at h
    exact h.congr fun N => by simp only [normalized,coefficient,level,lower]; ring

/-- Surviving terms before the integration by parts that replaces the score
by the ordered kernel and a logarithmic gradient correction. -/
def limiting (n : ℕ) (u : Term → ℝ) :=
  -u outerExchange - u outerSelf + √(((n:ℝ)+1)*(n+2)) * u pairUpTwo + u singleSame

theorem surviving (n : ℕ) (u : Term → ℝ) :
    (∑ i ∈ terms, limitCoefficient n i * u i) = limiting n u := by
  simp [terms,limitCoefficient,limiting]
  ring

/-- Passage along any subsequence of particle numbers tending to infinity.
Convergence of the scalar pairings is required only after rescaling each
input at its own level. -/
theorem tested_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ} (h : Tendsto N l atTop)
    (n : ℕ) {u : ι → Term → ℝ} {v : Term → ℝ}
    (p : ∀ i, Tendsto (fun j => rescale n (N j) (u j) i) l (𝓝 (v i))) :
    Tendsto (fun j => weight (N j) n * tested n (N j) (u j)) l (𝓝 (limiting n v)) := by
  rw [← surviving]
  have b := tendsto_finsetSum terms fun i _ => ((coefficient_limit n i).comp h).mul (p i)
  refine b.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop (n+2))] with j hj
  exact (rescale_tested hj (u j)).symm

end KacLandau.Hierarchy.Scaling
end
