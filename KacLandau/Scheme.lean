import KacLandau.Approx

/-!
# Consistent positive difference schemes

The bounds below use only the action of a single step on tests. In particular
no pointwise regularity of an evolved test is required.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace KacLandau

namespace Grid

variable (g : Grid) (m : ℕ)

theorem time_mono : Monotone (g.time m) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (g.pos _).le

theorem between {k l i : ℕ} (hi : i ∈ Set.Icc (min k l) (max k l)) :
    |g.time m i - g.time m l| ≤ |g.time m k - g.time m l| := by
  have h := g.time_mono m
  rcases le_total k l with a|a
  · rw [min_eq_left a,max_eq_right a] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr (h hi.2)),abs_of_nonpos (sub_nonpos.mpr (h a))]
    exact neg_le_neg (sub_le_sub (h hi.1) le_rfl)
  · rw [min_eq_right a,max_eq_left a] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr (h hi.1)),abs_of_nonneg (sub_nonneg.mpr (h a))]
    exact sub_le_sub (h hi.2) le_rfl

theorem chain_forward {F : ℕ → ℝ} {k l : ℕ} (hl : l ≤ k) {C : ℝ}
    (h : ∀ i ∈ Set.Icc l k, |F (i+1) - F i| ≤ g.step m * C) :
    |F k - F l| ≤ |g.time m k - g.time m l| * C := by
  rw [abs_of_nonneg (sub_nonneg.mpr (g.time_mono m hl)),← Finset.sum_Ico_sub F hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i hi => h i (Set.Ico_subset_Icc_self (Finset.mem_Ico.mp hi)))).trans_eq ?_)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hl]
  unfold time
  ring

theorem chain {F : ℕ → ℝ} {k l : ℕ} {C : ℝ}
    (h : ∀ i ∈ Set.Icc (min k l) (max k l), |F (i+1) - F i| ≤ g.step m * C) :
    |F k - F l| ≤ |g.time m k - g.time m l| * C := by
  rcases le_total k l with a|a
  · rw [min_eq_left a,max_eq_right a] at h
    rw [abs_sub_comm,abs_sub_comm (g.time m k)]
    exact g.chain_forward m a h
  · rw [min_eq_right a,max_eq_left a] at h
    exact g.chain_forward m a h

theorem linearize {F G : ℕ → ℝ} {ε C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |F (i+1) - F i - g.step m * G i| ≤ g.step m * ε)
    (b : ∀ i j, |G i - G j| ≤ ε + C * |g.time m i - g.time m j|) (k l : ℕ) :
    |F k - F l - (g.time m k - g.time m l) * G l| ≤
      |g.time m k - g.time m l| * (2 * ε + C * |g.time m k - g.time m l|) := by
  let H (i : ℕ) := F i - g.time m i * G l
  rw [show F k - F l - (g.time m k - g.time m l) * G l = H k - H l by unfold H; ring]
  apply g.chain m
  intro i hi
  rw [show H (i+1) - H i = (F (i+1) - F i - g.step m * G i) + g.step m * (G i - G l)
    by unfold H time; push_cast; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (g.pos m)]
  have t := (b i l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (g.between m hi) hc))
  exact (add_le_add (h i) (mul_le_mul_of_nonneg_left t (g.pos m).le)).trans_eq (by ring)

end Grid

structure Scheme (X : Type*) [MeasureSpace X] extends Grid where
  move : ℕ → Test X → Test X

namespace Scheme

variable {X : Type*} [MeasureSpace X] (S : Scheme X)

def atStep (m k : ℕ) (w : Test X) := (S.move m)^[k] w

def atTime (m : ℕ) (t : ℝ) (w : Test X) := S.atStep m (S.count m t) w

def value (f : X → ℝ) (w : Test X) (t : ℝ) :=
  limUnder subnet (fun m => pair f (S.atTime m t w))

structure Valid (f d : X → ℝ) : Prop where
  int : Integrable f
  int' : Integrable d
  consistent : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ v : Test X,
    |pair f (S.move m v) - pair f v - S.step m * pair d v| ≤ S.step m * ε

def Dense : Prop := ∀ f : X → ℝ, Integrable f → ∀ ε : ℝ, 0 < ε →
  ∃ g d : X → ℝ, S.Valid g d ∧ lOne (f - g) ≤ ε

variable {S} {f d : X → ℝ}

theorem Valid.jump (h : S.Valid f d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (w : Test X) (i : ℕ),
      |pair f (S.atStep m (i+1) w) - pair f (S.atStep m i w) -
        S.step m * pair d (S.atStep m i w)| ≤ S.step m * ε := by
  filter_upwards [h.consistent ε he] with m hm
  intro w i
  rw [atStep,Function.iterate_succ_apply']
  exact hm _

theorem Valid.lip (h : S.Valid f d) :
    ∀ᶠ m in atTop, ∀ (w : Test X) (k l : ℕ),
      |pair f (S.atStep m k w) - pair f (S.atStep m l w)| ≤
        |S.time m k - S.time m l| * (1 + lOne d) := by
  filter_upwards [h.jump one_pos] with m hm
  intro w k l
  apply S.toGrid.chain m (F := fun i => pair f (S.atStep m i w))
  intro i _
  refine (abs_sub_le _ (pair f (S.atStep m i w) + S.step m * pair d (S.atStep m i w)) _).trans ?_
  rw [← sub_sub,add_sub_cancel_left,abs_mul,abs_of_pos (S.pos m),mul_add]
  exact add_le_add (hm w i) (mul_le_mul_of_nonneg_left (pair_le h.int' _) (S.pos m).le)

theorem Dense.modulus (h : S.Dense) (hf : Integrable f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ (w : Test X) (k l : ℕ),
      |pair f (S.atStep m k w) - pair f (S.atStep m l w)| ≤
        ε + C * |S.time m k - S.time m l| := by
  obtain ⟨g,a,v,e⟩ := h _ hf _ (half_pos he)
  refine ⟨_,add_nonneg zero_le_one (lOne_nn a),?_⟩
  filter_upwards [v.lip] with m hm
  intro w k l
  refine (abs_sub_le _ (pair g (S.atStep m k w)) _).trans ?_
  refine (add_le_add ((pair_diff hf v.int _).trans e)
    (abs_sub_le _ (pair g (S.atStep m l w)) _)).trans ?_
  rw [abs_sub_comm (pair g (S.atStep m l w))]
  exact (add_le_add le_rfl (add_le_add (hm w k l)
    ((pair_diff hf v.int _).trans e))).trans_eq (by ring)

end Scheme
end KacLandau
end
