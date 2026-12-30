import KacLandau.ParabolicIterate

/-!
# Second-order remainder on positive time intervals

The estimate is local in time. A bound on the (r+2)-th difference after
time δ controls the first order expansion of the r-th difference at any
two mesh indices in the same interval.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Parabolic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x : ℕ → H} {B : ℝ}

theorem expansion {g : Grid} {m k l : ℕ} {f d : ℕ → ℝ}
    (e : ∀ i, f (i+1) - f i = g.step m * d i)
    (b : ∀ i, min k l ≤ i → |d (i+1) - d i| ≤ g.step m * B) :
    |f k - f l - (g.time m k - g.time m l) * d l| ≤
      |g.time m k - g.time m l| ^ 2 * B := by
  let F (i : ℕ) := f i - g.time m i * d l
  rw [show f k - f l - (g.time m k - g.time m l) * d l = F k - F l by unfold F; ring,
    sq,mul_assoc]
  apply g.chain m
  intro i hi
  have z : |d i - d l| ≤ |g.time m i - g.time m l| * B := by
    apply g.chain m
    exact fun j hj => b j (le_trans (le_min hi.1 (min_le_right k l)) hj.1)
  have p : 0 ≤ B := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (b k (min_le_left _ _))) (g.pos _)
  have r : F (i+1) - F i = g.step m * (d i - d l) := by
    unfold F Grid.time
    push_cast
    linarith [e i]
  rw [r,abs_mul,abs_of_pos (g.pos m)]
  exact mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_right (g.between m hi) p)) (g.pos _).le

theorem floor_bound (g : Grid) (m : ℕ) (t : ℝ) :
    t ≤ (g.count m t + 1:ℝ) * g.step m :=
  ((div_lt_iff₀ (g.pos m)).mp (Nat.lt_floor_add_one (t / g.step m))).le

def evaluate (g : Grid) (X : ℕ → ℕ → H) (m r : ℕ) (t : ℝ) :=
  iter (X m) (g.step m) r (2 * (double g).count m t)

def sampledTime (g : Grid) (m : ℕ) (t : ℝ) := (double g).time m ((double g).count m t)

structure Trajectory (X : ℕ → ℕ → H) (B : ℝ) : Prop where
  symm : ∀ m, Symmetric (X m)
  first : ∀ m, ‖X m 0‖ ≤ B

variable {X : ℕ → ℕ → H}

theorem Trajectory.bound (a : Trajectory X B) (g : Grid) (m r : ℕ) {t : ℝ} (p : 0 < t) :
    ‖evaluate g X m r t‖ ≤ cost B t r :=
  (a.symm m).even_bound (g.pos _) p _ _ (floor_bound (double g) m t) (a.first _)

theorem Trajectory.expansion (a : Trajectory X B) (g : Grid) (m r : ℕ) (w : H)
    {δ s t : ℝ} (p : 0 < δ) (u : δ ≤ s) (v : δ ≤ t) :
    |⟪evaluate g X m r s,w⟫ - ⟪evaluate g X m r t,w⟫ -
      (sampledTime g m s - sampledTime g m t) * ⟪evaluate g X m (r+1) t,w⟫| ≤
      |sampledTime g m s - sampledTime g m t| ^ 2 * (cost B δ (r+2) * ‖w‖) := by
  let j := double g
  refine Parabolic.expansion (g := j) (m := m) (k := j.count m s) (l := j.count m t)
    (f := sample (X m) (g.step m) r w) (d := sample (X m) (g.step m) (r+1) w)
    (step_eq _ (g.pos m) _ _) ?_
  intro i hi
  have b : δ ≤ (i+1:ℝ) * (2 * g.step m) := by
    rcases min_le_iff.mp hi with k|k
    · refine (u.trans (floor_bound j m s)).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr k) _) (j.pos m).le
    · refine (v.trans (floor_bound j m t)).trans ?_
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr k) _) (j.pos m).le
  rw [step_eq _ (g.pos m),abs_mul,abs_of_pos (mul_pos two_pos (g.pos m))]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((a.symm m).even_bound (g.pos _) p _ i b (a.first _))
      (norm_nonneg _))) (j.pos m).le

end KacLandau.Parabolic
end
