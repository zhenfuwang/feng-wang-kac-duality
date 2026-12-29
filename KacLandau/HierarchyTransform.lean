import KacLandau.Cluster

/-!
# Finite differences on the lattice of particle labels

In §4 multiplication by the number of retained labels becomes a diagonal
operator plus the sum of all one-label deletions after cluster inversion.
Applying it twice generates ordered deletions.
-/

noncomputable section
open Finset
namespace KacLandau.Hierarchy
open Cluster

variable {N : ℕ}
abbrev Labels (N : ℕ) := Finset (Fin N)
abbrev Table (N : ℕ) := Labels N → ℝ

def down (u : Table N) (s : Labels N) : ℝ := ∑ i ∈ s, u (s.erase i)

theorem contrast_linear (a b : ℝ) (u v : Table N) (s : Labels N) :
    contrast (fun t => a * u t + b * v t) s =
      a * contrast u s + b * contrast v s := by
  simp only [contrast, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem contrast_sum {ι : Type*} (A : Finset ι) (u : ι → Table N) (s : Labels N) :
    contrast (fun t => ∑ i ∈ A, u i t) s = ∑ i ∈ A, contrast (u i) s := by
  simp only [contrast, mul_sum]
  rw [sum_comm]

theorem contrast_gate (i : Fin N) (u : Table N) (s : Labels N) :
    contrast (fun t => if i ∈ t then u t else 0) s =
      if i ∈ s then contrast u s + contrast u (s.erase i) else 0 := by
  by_cases h : i ∈ s
  · rw [ite_eq_left h]
    have aux (v : Table N) : contrast v s =
        contrast (fun t => v (insert i t)) (s.erase i) - contrast v (s.erase i) := by
      rw [← contrast_insert v (notMem_erase _ _), insert_erase h]
    rw [aux (fun t => if i ∈ t then u t else 0), aux u]
    simp only [mem_insert, true_or, ↓reduceIte, sub_add_cancel]
    suffices contrast (fun t => if i ∈ t then u t else 0) (s.erase i) = 0 by
      rw [this, sub_zero]
    exact sum_eq_zero fun t ht => by
      simp only [ite_eq_right (notMem_of_mem_powerset_of_notMem ht (notMem_erase _ _)), mul_zero]
  rw [ite_eq_right h]
  exact sum_eq_zero fun t ht => by
    simp only [ite_eq_right (notMem_of_mem_powerset_of_notMem ht h), mul_zero]

theorem contrast_sum_labels (u : Fin N → Table N) (s : Labels N) :
    contrast (fun t => ∑ i ∈ t, u i t) s =
      ∑ i ∈ s, (contrast (u i) s + contrast (u i) (s.erase i)) := by
  have e (t : Labels N) : ∑ i ∈ t, u i t =
      ∑ i : Fin N, if i ∈ t then u i t else 0 := by simp
  simp only [e]
  rw [contrast_sum univ (fun i t => if i ∈ t then u i t else 0)]
  simp only [contrast_gate, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem contrast_card (u : Table N) (s : Labels N) :
    contrast (fun t => (t.card : ℝ) * u t) s =
      s.card * contrast u s + down (contrast u) s := by
  simpa only [sum_add_distrib, down, sum_const, nsmul_eq_mul] using
    contrast_sum_labels (fun _ => u) s

theorem contrast_card_sq (u : Table N) (s : Labels N) :
    contrast (fun t => (t.card : ℝ)^2 * u t) s =
      (s.card : ℝ)^2 * contrast u s + (2 * s.card - 1) * down (contrast u) s +
        down (down (contrast u)) s := by
  simp only [sq, mul_assoc, contrast_card]
  have h : down (contrast fun t => (t.card : ℝ) * u t) s =
      ((s.card : ℝ) - 1) * down (contrast u) s + down (down (contrast u)) s := by
    unfold down
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [contrast_card, card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨_,hi⟩), Nat.cast_one]
    rfl
  rw [h]
  ring

/-- A quadratic coefficient on marginals contributes its first and second
backward differences to the lower correlations. -/
theorem contrast_quadratic (a b c : ℝ) (u : Table N) (s : Labels N) :
    contrast (fun t => (a * (t.card : ℝ)^2 + b * t.card + c) * u t) s =
      (a * (s.card : ℝ)^2 + b * s.card + c) * contrast u s +
      (a * (2 * s.card - 1) + b) * down (contrast u) s +
      a * down (down (contrast u)) s := by
  have r := contrast_linear 1 c (fun t => a * ((t.card : ℝ)^2 * u t) +
    b * (t.card * u t)) u s
  rw [contrast_linear a b (fun t => (t.card : ℝ)^2 * u t) (fun t => t.card * u t),
    contrast_card_sq, contrast_card] at r
  refine Eq.trans (congrArg (fun v => contrast v s) (funext fun t => ?_)) (r.trans ?_) <;>
    ring

end KacLandau.Hierarchy
end
