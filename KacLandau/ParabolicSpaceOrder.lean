import KacLandau.ParabolicSpaceBasic

/-! # Spatial Sobolev derivatives with compact representatives -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

/-- Keep a compactly supported representative at each differentiation. -/
def Order : ℕ → (Config n → ℝ) → Prop :=
  Nat.rec (motive := fun _ => (Config n → ℝ) → Prop) Localized
    (fun _ prev u => Localized u ∧ ∀ i : Index n, ∃ v, prev v ∧ WeakDir (unit i) u v)

theorem Order.loc (h : Order k u) : Localized u := by
  cases k with
  | zero => exact h
  | succ k => exact (show Localized u ∧ _ from h).1

theorem Order.next (h : Order (k+1) u) (i : Index n) :
    ∃ v, Order k v ∧ WeakDir (unit i) u v := (show Localized u ∧ _ from h).2 i

theorem Order.step (p : Localized u)
    (d : ∀ i : Index n, ∃ v, Order k v ∧ WeakDir (unit i) u v) :
    Order (k+1) u := And.intro p d

theorem Order.lower (h : Order (k+1) u) : Order k u := by
  induction k generalizing u with
  | zero => exact h.loc
  | succ k ih =>
    refine step h.loc fun i => ?_
    obtain ⟨v,r,s⟩ := h.next i
    exact ⟨v,ih r,s⟩

theorem pair_int (p : Localized u) (h : CoreTest ψ) :
    Integrable (fun x => u x * ψ x) := p.lp.integrable_mul h.lp

theorem WeakDir.add (h : WeakDir a u v) (l : WeakDir a g w)
    (p : Localized u) (q : Localized v) (r : Localized g) (s : Localized w) :
    WeakDir a (fun x => u x + g x) (fun x => v x + w x) := by
  intro ψ d
  simp only [add_mul]
  rw [integral_add (pair_int q d) (pair_int s d),
    integral_add (pair_int p (d.der a)) (pair_int r (d.der a)),
    h ψ d,l ψ d]
  ring

theorem WeakDir.mul (h : WeakDir a u v) (p : Localized u) (q : Localized v)
    (d : ContDiff ℝ ∞ g) :
    WeakDir a (fun x => g x * u x) (fun x => g x * v x + dir a g x * u x) := by
  intro ψ c
  have y := h _ (c.mul d)
  simp only [dir_mul _ _ (d.differentiable (by simp)) c.diff,mul_add] at y
  rw [integral_add (pair_int p ((c.der a).mul d))
    (pair_int p (show CoreTest (fun x => ψ x * dir a g x) from ⟨c.smooth.mul (dir_smooth a d),c.compact.mul_right⟩))] at y
  simp only [add_mul]
  rw [integral_add (pair_int (q.mul d) c)
    (pair_int (p.mul (dir_smooth a d)) c)]
  simp only [mul_assoc,mul_left_comm,mul_comm] at y ⊢
  linarith only [y]

theorem Order.add (h : Order k u) (q : Order k g) : Order k (fun x => u x + g x) := by
  have j : Localized (fun x => u x + g x) :=
    ⟨h.loc.lp.add q.loc.lp,h.loc.compact.add q.loc.compact⟩
  induction k generalizing u g with
  | zero => exact j
  | succ k ih =>
    refine step j fun i => ?_
    obtain ⟨v,r,s⟩ := h.next i
    obtain ⟨w,a,b⟩ := q.next i
    exact ⟨_,ih r a ⟨r.loc.lp.add a.loc.lp,r.loc.compact.add a.loc.compact⟩,
      s.add b h.loc r.loc q.loc a.loc⟩

theorem Order.mul (h : Order k u) (d : ContDiff ℝ ∞ g) : Order k (fun x => g x * u x) := by
  induction k generalizing u g with
  | zero => exact h.loc.mul d
  | succ k ih =>
    refine step (h.loc.mul d) fun i => ?_
    obtain ⟨v,r,s⟩ := h.next i
    exact ⟨_,(ih r d).add (ih h.lower (dir_smooth _ d)),s.mul h.loc r.loc d⟩

theorem Order.zero (k : ℕ) : Order k (fun _ : Config n => (0:ℝ)) := by
  have z : Localized (fun _ : Config n => (0:ℝ)) := ⟨MemLp.zero,HasCompactSupport.zero⟩
  induction k with
  | zero => exact z
  | succ k ih => exact step z fun _ => ⟨_,ih,fun _ _ => by simp⟩

theorem Order.sum {ι : Type} (s : Finset ι) {f : ι → Config n → ℝ}
    (h : ∀ i, Order k (f i)) : Order k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero k
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end KacLandau.Parabolic.Interior
end
