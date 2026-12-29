import KacLandau.HierarchyTransform
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Marginal and correlation hierarchies at finite N

We give the identities at the level of scalar contractions, so they can
be used after testing a distribution. The four entries are the internal
pair sum, the mixed pair sum, the two-variable V term, and the one-variable
time score. The latter two are contractions before multiplication by their
combinatorial prefactors. The mixed sum ranges over retained labels.
-/

noncomputable section
open Finset
namespace KacLandau.Hierarchy
open Cluster
variable {N : ℕ}

/-- Count the ordered internal, mixed and external pairs in Lemma 4.1.
The diagonal is removed in the external block. The score is also counted
once per external label from differentiating the reference density. -/
theorem marginal_count (s : Labels N) (L : Fin N → Fin N → ℝ)
    (B : Fin N → ℝ) (V Q : ℝ) (hN : 0 < N)
    (symm : ∀ i j, L i j = L j i)
    (cross : ∀ i ∈ s, ∀ j ∈ sᶜ, L i j = B i)
    (out : ∀ i ∈ sᶜ, ∀ j ∈ sᶜ, L i j = if j = i then 0 else 2 * (Q - V)) :
    -(∑ i, ∑ j, L i j) / (2 * (N : ℝ)) + ∑ _i ∈ sᶜ, Q =
      -(∑ i ∈ s, ∑ j ∈ s, L i j) / (2 * (N : ℝ)) -
        (N - (s.card : ℝ)) / N * (∑ i ∈ s, B i) +
        (N - (s.card : ℝ)) * (N - (s.card : ℝ) - 1) / N * V +
        ((s.card : ℝ) + 1) * (N - (s.card : ℝ)) / N * Q := by
  have c : (sᶜ.card : ℝ) = N - (s.card : ℝ) := by
    rw [card_compl, Nat.cast_sub (card_le_univ s), Fintype.card_fin]
  have m : ∑ i ∈ s, ∑ j ∈ sᶜ, L i j = (N - (s.card : ℝ)) * ∑ i ∈ s, B i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_congr rfl (cross i hi), sum_const, nsmul_eq_mul, c]
  have r : ∑ i ∈ sᶜ, ∑ j ∈ s, L i j = (N - (s.card : ℝ)) * ∑ i ∈ s, B i := by
    rw [sum_comm, ← m]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm j i
  have d : ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, L i j =
      (N - (s.card : ℝ)) * ((N - (s.card : ℝ) - 1) * (2 * (Q - V))) := by
    have e (i : Fin N) (hi : i ∈ sᶜ) :
        (∑ j ∈ sᶜ, L i j) = (N - (s.card : ℝ) - 1) * (2 * (Q - V)) := by
      rw [← add_sum_erase _ _ hi, out i hi i hi, ite_eq_left rfl, zero_add]
      have f (j) (hj : j ∈ sᶜ.erase i) : L i j = 2 * (Q - V) := by
        rw [out i hi j (mem_erase.mp hj).2, ite_eq_right (mem_erase.mp hj).1]
      rw [sum_congr rfl f, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
        Nat.cast_sub (card_pos.mpr ⟨_, hi⟩), Nat.cast_one, c]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, c]
  have e (i : Fin N) : ∑ j, L i j = ∑ j ∈ s, L i j + ∑ j ∈ sᶜ, L i j :=
    (sum_add_sum_compl s _).symm
  rw [← sum_add_sum_compl s (fun i => ∑ j, L i j)]
  simp only [e, sum_add_distrib, m, r, d, sum_const, nsmul_eq_mul, c]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def marginalRhs (A B V Q : Table N) (s : Labels N) :=
  -A s / (2 * (N : ℝ)) - (N - (s.card : ℝ)) / N * B s +
  (N - (s.card : ℝ)) * (N - (s.card : ℝ) - 1) / N * V s +
  ((s.card : ℝ) + 1) * (N - (s.card : ℝ)) / N * Q s

/-- Four lines of Lemma 4.2. The ordered double sum in each last line
counts every unordered pair twice. -/
def correlationRhs (A B V Q : Table N) (s : Labels N) :=
  -A s / (2 * (N : ℝ)) +
  (-(N - (s.card : ℝ)) / N * B s + down B s / N) +
  ((N - (s.card : ℝ)) * (N - (s.card : ℝ) - 1) / N * V s -
    2 * (N - (s.card : ℝ)) / N * down V s + down (down V) s / N) +
  (((s.card : ℝ) + 1) * (N - (s.card : ℝ)) / N * Q s +
    (N - 2 * (s.card : ℝ)) / N * down Q s - down (down Q) s / N)

theorem contrast_rhs (A B V Q : Table N) (s : Labels N) :
    contrast (marginalRhs A B V Q) s =
      correlationRhs (contrast A) (contrast B) (contrast V) (contrast Q) s := by
  let F (x y z : ℝ) (u : Table N) (t : Labels N) :=
    (x * (t.card : ℝ)^2 + y * t.card + z) * u t
  let G := F 0 1 (-N) B
  let H := F 1 (1 - 2 * N) (N * ((N : ℝ) - 1)) V
  let K := F (-1) ((N : ℝ) - 1) N Q
  have e : marginalRhs A B V Q = fun t =>
      (-1 / (2 * (N : ℝ))) * A t + (1 / (N : ℝ)) *
        (1 * G t + 1 * (1 * H t + 1 * K t)) := by
    funext t
    unfold marginalRhs G H K F
    ring
  rw [e, contrast_linear _ _ A (fun t => 1 * G t + 1 * (1 * H t + 1 * K t)),
    contrast_linear 1 1 G (fun t => 1 * H t + 1 * K t), contrast_linear 1 1 H K]
  unfold G H K F correlationRhs
  rw [contrast_quadratic, contrast_quadratic, contrast_quadratic]
  ring

/-- Differentiation of the alternating sum uses only the marginal
equations at subsets of the current label set. -/
theorem correlation_hierarchy (M : ℝ → Table N) (A B V Q : Table N) (s : Labels N)
    (t : ℝ) (h : ∀ u ⊆ s,
      HasDerivAt (fun r => M r u) (marginalRhs A B V Q u) t) :
    HasDerivAt (fun r => contrast (M r) s)
      (correlationRhs (contrast A) (contrast B) (contrast V) (contrast Q) s) t := by
  rw [← contrast_rhs]
  exact HasDerivAt.fun_sum fun u hu => (h u (mem_powerset.mp hu)).const_mul _

end KacLandau.Hierarchy
end
