import KacLandau.HierarchyScalingFinite

/-! # Lemma 4.2 with two distinguished external coordinates

The same linear functional is applied to all the marginals of a fixed
ambient configuration. Its values form a table. A collision edge kills
functions depending on neither endpoint. A centered two-variable kernel
kills functions omitting either of its arguments. -/

noncomputable section
open Finset
namespace KacLandau.Hierarchy.Rows
open Cluster Scaling Term
variable {R : ℕ} {p q : Fin R} {s : Labels R}

inductive Kind (R : ℕ)
  | edge (i j : Fin R)
  | kernel
  | score

abbrev Data (R : ℕ) := Kind R → Table R

def diff (M : Data R) : Data R := fun k => contrast (M k)

structure Centered (p q : Fin R) (M : Data R) : Prop where
  diag : ∀ i t, M (.edge i i) t = 0
  edge : ∀ i j t, i ∉ t → j ∉ t → M (.edge i j) t = 0
  first : ∀ t, p ∉ t → M .kernel t = 0
  second : ∀ t, q ∉ t → M .kernel t = 0
  score : ∀ t, p ∉ t → M .score t = 0

theorem Centered.diff {M : Data R} (h : Centered p q M) : Centered p q (Rows.diff M) := by
  have z {k : Kind R} {t : Labels R} (a : ∀ u ⊆ t, M k u = 0) : Rows.diff M k t = 0 := by
    exact sum_eq_zero fun u hu => by rw [a u (mem_powerset.mp hu),mul_zero]
  exact ⟨fun i _ => z (fun u _ => h.diag i u),
    fun i j _ hi hj => z (fun u hu => h.edge i j u (mt (@hu i) hi) (mt (@hu j) hj)),
    fun _ hp => z (fun u hu => h.first u (mt (@hu p) hp)),
    fun _ hq => z (fun u hu => h.second u (mt (@hu q) hq)),
    fun _ hp => z (fun u hu => h.score u (mt (@hu p) hp))⟩

def inner (M : Data R) (s : Labels R) := ∑ i ∈ s, ∑ j ∈ s, M (.edge i j) s
def outer (p : Fin R) (M : Data R) (s : Labels R) := ∑ i ∈ s, M (.edge i p) (insert p s)
def two (p q : Fin R) (M : Data R) (s : Labels R) := M .kernel (insert p (insert q s))
def one (p : Fin R) (M : Data R) (s : Labels R) := M .score (insert p s)

def shift (p : Fin R) (C : Data R) (s : Labels R) :=
  ∑ i ∈ s, C (.edge i p) (insert p (s.erase i))
def keep (p : Fin R) (C : Data R) (s : Labels R) := ∑ i ∈ s, C (.edge i p) s
def drop (C : Data R) (s : Labels R) :=
  ∑ i ∈ s, ∑ j ∈ s, (C (.edge i j) (s.erase i) + C (.edge i j) (s.erase j))

def termsOf (p q : Fin R) (s : Labels R) (C : Data R) : Term → ℝ
  | innerSame => inner C s
  | innerDrop => drop C s
  | external => outer p C s
  | outerReplace => down (outer p C) s
  | outerExchange => shift p C s
  | externalDrop => down (shift p C) s
  | outerSelf => keep p C s
  | diagonalDrop => down (keep p C) s
  | pairUpTwo => two p q C s
  | pairUp => down (two p q C) s
  | kernelSame => down (down (two p q C)) s / 2
  | scoreUp => one p C s
  | singleSame => down (one p C) s
  | scoreDrop => down (down (one p C)) s / 2

variable {M : Data R} (h : Centered p q M)
include h

theorem inner_eq (s : Labels R) :
    contrast (inner M) s = inner (diff M) s + drop (diff M) s := by
  rw [inner,drop,← sum_add_distrib]
  unfold inner
  rw [contrast_sum_labels (fun i t => ∑ j ∈ t, M (.edge i j) t)]
  refine sum_congr rfl fun i hi => ?_
  rw [contrast_sum_labels (fun j => M (.edge i j)),contrast_sum_labels (fun j => M (.edge i j))]
  have e : (∑ j ∈ s.erase i, (contrast (M (.edge i j)) (s.erase i) +
      contrast (M (.edge i j)) ((s.erase i).erase j))) =
      ∑ j ∈ s, diff M (.edge i j) (s.erase i) := by
    rw [← add_sum_erase _ _ hi, h.diff.diag,zero_add]
    refine sum_congr rfl fun j _ => ?_
    have a := h.diff.edge i j ((s.erase i).erase j)
      (notMem_mono (erase_subset _ _) (notMem_erase _ _)) (notMem_erase _ _)
    unfold diff at *
    rw [a,add_zero]
  rw [e,sum_add_distrib,sum_add_distrib]
  unfold diff
  ring

theorem outer_eq (hp : p ∉ s) :
    contrast (outer p M) s = outer p (diff M) s + shift p (diff M) s + keep p (diff M) s := by
  unfold outer shift keep
  rw [contrast_sum_labels (fun i t => M (.edge i p) (insert p t)),← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e := notMem_mono (erase_subset i s) hp
  have b := h.diff.edge i p _ (notMem_erase _ _) e
  unfold diff at *
  rw [contrast_insert _ hp,contrast_insert _ e,b]
  ring

theorem two_eq (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q) :
    contrast (two p q M) s = two p q (diff M) s := by
  have a := h.diff.first s hp
  have b := h.diff.second (insert p s) (by simp [d.symm,hq])
  have c := h.diff.first (insert q s) (by simp [d,hp])
  unfold two diff at *
  rw [contrast_insert _ (show p ∉ insert q s by simp [d,hp]),c,sub_zero,
    contrast_insert _ hq]
  rw [contrast_insert _ hp,a,sub_zero] at b
  rw [b,sub_zero]

theorem one_eq (hp : p ∉ s) : contrast (one p M) s = one p (diff M) s := by
  have a := h.diff.score s hp
  unfold one diff at *
  rw [contrast_insert _ hp,a,sub_zero]

theorem split (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q) :
    Split (contrast (inner M)) (contrast (outer p M)) (contrast (two p q M))
      (contrast (one p M)) s (termsOf p q s (diff M)) := by
  refine ⟨inner_eq h s, outer_eq h hp, ?_, two_eq h hp hq d, ?_, ?_, one_eq h hp, ?_, ?_⟩
  · simp only [down,termsOf,← sum_add_distrib]
    exact sum_congr rfl fun i _ => outer_eq h (notMem_mono (erase_subset i s) hp)
  · exact sum_congr rfl fun i _ => two_eq h (notMem_mono (erase_subset i s) hp)
      (notMem_mono (erase_subset i s) hq) d
  · rw [termsOf,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      two_eq h (notMem_mono ((erase_subset j _).trans (erase_subset i s)) hp)
        (notMem_mono ((erase_subset j _).trans (erase_subset i s)) hq) d
  · exact sum_congr rfl fun i _ => one_eq h (notMem_mono (erase_subset i s) hp)
  · rw [termsOf,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      one_eq h (notMem_mono ((erase_subset j _).trans (erase_subset i s)) hp)

/-- The ambient configuration can be kept fixed while N varies. -/
def rhs (N : ℕ) (p q : Fin R) (M : Data R) (s : Labels R) :=
  -inner M s / (2 * (N:ℝ)) - (N - (s.card : ℝ)) / N * outer p M s +
    (N - (s.card : ℝ)) * (N - (s.card : ℝ) - 1) / N * two p q M s +
    ((s.card : ℝ) + 1) * (N - (s.card : ℝ)) / N * one p M s

theorem fourteen (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q) (N : ℕ) :
    contrast (rhs N p q M) s = tested s.card N (termsOf p q s (diff M)) := by
  have r := split h hp hq d
  let F (x y z : ℝ) (u : Table R) (t : Labels R) :=
    (x * (t.card : ℝ)^2 + y * t.card + z) * u t
  let G := F 0 1 (-N) (outer p M)
  let H := F 1 (1 - 2 * N) (N * ((N : ℝ) - 1)) (two p q M)
  let K := F (-1) ((N : ℝ) - 1) N (one p M)
  have e : rhs N p q M = fun t =>
      (-1 / (2 * (N : ℝ))) * inner M t + (1 / (N : ℝ)) *
        (1 * G t + 1 * (1 * H t + 1 * K t)) := by
    funext t
    unfold rhs G H K F
    ring
  rw [e,contrast_linear _ _ (inner M) (fun t => 1 * G t + 1 * (1 * H t + 1 * K t)),
    contrast_linear 1 1 G (fun t => 1 * H t + 1 * K t),contrast_linear 1 1 H K]
  unfold G H K F
  rw [contrast_quadratic,contrast_quadratic,contrast_quadratic,r.inner,r.mixed,r.mixedDrop,
    r.interaction,r.interactionDrop,r.interactionDropTwo,r.transport,r.transportDrop,
    r.transportDropTwo]
  simp only [tested,terms,sum_insert,mem_insert,mem_singleton,reduceCtorEq,or_self,
    not_false_eq_true,sum_singleton,coefficient]
  ring

theorem derivative (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q) (N : ℕ)
    (y : ℝ → Table R) (t : ℝ)
    (a : ∀ u ⊆ s, HasDerivAt (fun r => y r u) (rhs N p q M u) t) :
    HasDerivAt (fun r => contrast (y r) s) (tested s.card N (termsOf p q s (diff M))) t := by
  rw [← fourteen h hp hq d]
  exact HasDerivAt.fun_sum fun u hu => (a u (mem_powerset.mp hu)).const_mul _

end KacLandau.Hierarchy.Rows
end
