import KacLandau.ParabolicSpaceOrder
import KacLandau.ParabolicSpaceEstimate

/-! # Differentiating the stationary equation in the sense of distributions -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {A : Index n → Index n → Config n → ℝ}
    {F : Index n → Config n → ℝ} {κ : ℝ}

theorem WeakDir.pair_two (r : WeakDir a u v) (p : Localized u) (q : Localized v)
    (d : ContDiff ℝ ∞ g) (c : CoreTest ψ)
    (s : WeakDir b (fun x => dir a g x * u x) w) :
    (∫ x, g x * v x * dir b ψ x) - (∫ x, w x * ψ x) =
      -∫ x, g x * u x * dir b (dir a ψ) x := by
  have y := (r.mul p q d) _ (c.der b)
  simp only [add_mul] at y
  rw [integral_add (pair_int (q.mul d) (c.der b))
    (pair_int (p.mul (dir_smooth a d)) (c.der b)),dir_swap c a b] at y
  rw [s _ c,sub_neg_eq_add,y]

theorem EquilibriumEq.differentiate (q : EquilibriumEq A F g u) (h : Diffusion κ A)
    (p : Order (k+1) u) (f : ∀ i, Order (k+1) (F i)) (l : Order (k+1) g)
    (i : Index n) :
    ∃ (v G : Config n → ℝ) (Y : Index n → Config n → ℝ),
      WeakDir (unit i) u v ∧ Order k v ∧ Order k G ∧ (∀ j, Order k (Y j)) ∧ EquilibriumEq A Y G v := by
  obtain ⟨v,pv,r⟩ := p.next i
  obtain ⟨G,pg,t⟩ := l.next i
  choose R pr y using fun j => (f j).next i
  choose W pw z using fun j m => (p.mul (dir_smooth (unit i) (h.smooth j m))).next m
  let Y (j : Index n) (x : Config n) := R j x - ∑ m, W j m x
  have ly (j) : Order k (Y j) := by
    have c := (pr j).add ((Order.sum Finset.univ (pw j)).mul
      (contDiff_const (c := (-1:ℝ))))
    simpa only [neg_one_mul,← sub_eq_add_neg,Y] using c
  refine ⟨v,G,Y,r,pv,pg,ly,fun ψ c => ?_⟩
  rw [t _ c,q _ (c.der _),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (m) := r.pair_two p.loc pv.loc (h.smooth j m) (c.der (unit j)) (z j m)
  have e' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun m _ => e m)
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,dir_swap c (unit i) (unit j)] at e'
  have b : (∫ x, Y j x * dir (unit j) ψ x) =
      -(∫ x, F j x * dir (unit j) (dir (unit i) ψ) x)
        - ∑ m, ∫ x, W j m x * dir (unit j) ψ x := by
    have d (m) := pair_int (pw j m).loc (c.der (unit j))
    simp only [Y,sub_mul,Finset.sum_mul]
    rw [integral_sub (pair_int (pr j).loc (c.der (unit j)))
        (integrable_finsetSum _ (fun m _ => d m)),
      integral_finsetSum _ (fun m _ => d m),y j _ (c.der _),dir_swap c (unit i) (unit j)]
  simp only [dir_swap c (unit j),dir_swap (c.der (unit i)) (unit j)] at b e' ⊢
  linarith only [e',b]

theorem EquilibriumEq.bootstrap (q : EquilibriumEq A F g u) (h : Diffusion κ A)
    (p : Order k u) (f : ∀ i, Order k (F i)) (l : Order k g) :
    Order (k+1) u := by
  induction k generalizing u g F with
  | zero => exact Order.step p.loc (q.gradient h p.loc (fun i => (f i).loc) l.loc)
  | succ k ih =>
    refine Order.step p.loc fun i => ?_
    obtain ⟨v,G,Y,d,pv,pg,py,z⟩ := q.differentiate h p f l i
    exact ⟨v,ih z pv py pg,d⟩

end KacLandau.Parabolic.Interior
end
