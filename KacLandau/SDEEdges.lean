import KacLandau.SDECoefficients

/-!
# From independent edge increments to the ordered particle equations

Each unordered pair contributes one three-dimensional driver. Only its
strict upper triangular entries are used. For every array of increments
the independent-edge representation agrees with the ordered sums in §1.2.
-/

noncomputable section
open Finset
namespace KacLandau.SDE

variable {n : ℕ}

def edges (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun e => e.1 < e.2)

@[simp] theorem mem_edges (e : Fin n × Fin n) : e ∈ edges n ↔ e.1 < e.2 := by
  simp [edges]

theorem sum_edges {E : Type*} [AddCommMonoid E] (f : Fin n → Fin n → E)
    (d : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ e ∈ edges n, (f e.1 e.2 + f e.2 e.1) := by
  rw [edges,sum_add_distrib,sum_filter,sum_filter,Fintype.sum_prod_type,
    Fintype.sum_prod_type,sum_comm (f := fun i j => if i < j then f j i else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · simp [h,d]
  · simp [h,h.not_gt]

theorem paired_sum (q : Fin n → Fin n → Velocity) (skew : ∀ i j, q j i = -q i j)
    (diag : ∀ i, q i i = 0) (k : Fin n) :
    (∑ e ∈ edges n, kick e.1 e.2 (q e.1 e.2)) k = ∑ j, q k j := by
  have p := sum_edges (fun i j => if k = i then q i j else 0)
    (fun i => by simp [diag])
  rw [sum_comm] at p
  simp only [sum_ite_eq,mem_univ,↓reduceIte] at p
  rw [p,Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [kick_apply,skew e.1 e.2,sub_eq_add_neg]
  split_ifs <;> simp

abbrev Increments (n : ℕ) := Fin n → Fin n → Axis → ℝ

def oriented (u : Increments n) (i j : Fin n) (a : Axis) :=
  if i < j then u i j a else if j < i then -u j i a else 0

theorem oriented_skew (u : Increments n) (i j : Fin n) (a : Axis) :
    oriented u j i a = -oriented u i j a := by
  rcases lt_trichotomy i j with h|h|h
  · simp [oriented,h,h.not_gt]
  · simp [oriented,h]
  · simp [oriented,h,h.not_gt]

variable (γ : ℝ) (x : Config n)

def field (γ : ℝ) (x : Config n) : Config n :=
  (2 / (n : ℝ)) • ∑ e ∈ edges n, kick e.1 e.2 (b γ (x e.1 - x e.2))

def noise (γ : ℝ) (x : Config n) (e : Fin n × Fin n) (a : Axis) : Config n :=
  √(2 / (n : ℝ)) • kick e.1 e.2 (column γ (x e.1 - x e.2) a)

theorem field_apply (k : Fin n) :
    field γ x k = (2 / (n : ℝ)) • ∑ j, b γ (x k - x j) := by
  rw [field,Pi.smul_apply]
  congr 1
  exact paired_sum (fun i j => b γ (x i - x j))
    (fun i j => by rw [← neg_sub (x i),b_neg]) (by simp) k

theorem noise_apply (u : Increments n) (k : Fin n) :
    (∑ e ∈ edges n, ∑ a, u e.1 e.2 a • noise γ x e a) k =
      √(2 / (n : ℝ)) • ∑ j, ∑ a, oriented u k j a • column γ (x k - x j) a := by
  let q := fun i j => ∑ a, oriented u i j a • column γ (x i - x j) a
  have s (i j) : q j i = -q i j := by
    unfold q
    rw [← sum_neg_distrib,← neg_sub (x i)]
    exact sum_congr rfl fun a _ => by rw [column_neg,oriented_skew u i j,neg_smul]
  have d (i) : q i i = 0 := by simp [q,oriented]
  change _ = √(2 / (n : ℝ)) • ∑ j, q k j
  rw [← paired_sum q s d,← Pi.smul_apply,Finset.smul_sum]
  refine congrFun (sum_congr rfl fun e he => ?_) k
  have l := (mem_edges e).mp he
  simp only [q,oriented,l,↓reduceIte,map_sum,map_smul,Finset.smul_sum,noise]
  exact sum_congr rfl fun a _ => smul_comm _ _ _

end KacLandau.SDE
end
