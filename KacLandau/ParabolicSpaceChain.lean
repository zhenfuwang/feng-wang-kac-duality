import KacLandau.ParabolicSpaceRepresentative

/-! # A closed finite graph of distributional powers -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {L : Generator (Config n)} {W : ℕ → ℝ → Space (Config n)} {t : ℝ}

abbrev depth (n : ℕ) := degree n + 1 + 2
abbrev Data (n : ℕ) := Fin (depth n + 1) → Space (Config n)

def relation (L : Generator (Config n)) (X : Data n) :=
  ∀ i : Fin (depth n), ∀ ψ, CoreTest ψ →
    (∫ x, X i.succ x * ψ x) = ∫ x, X i.castSucc x * L ψ x

def jet (W : ℕ → ℝ → Space (Config n)) (r : ℕ) (t : ℝ) : Data n :=
  fun i => W (i.val+r) t

theorem jet_relation (p : Powers L W) (ht : 0 < t) (r : ℕ) :
    relation L (jet W r t) := by
  intro i ψ j
  unfold jet
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_add]
  exact p _ _ ht _ j.smooth j.compact

theorem rel_inner (d : Core L) (X : Data n) :
    relation L X ↔ ∀ i : Fin (depth n), ∀ ψ, ∀ q : CoreTest ψ,
      ⟪X i.succ,q.lp.toLp ψ⟫ =
        ⟪X i.castSucc,(CoreTest.lp (show CoreTest (L ψ) from
          ⟨(d ψ q.smooth q.compact).1,(d ψ q.smooth q.compact).2⟩)).toLp (L ψ)⟫ := by
  simp only [hilbert_pair]
  rfl

def graph (d : Core L) : Submodule ℝ (Data n) where
  carrier := {X | relation L X}
  zero_mem' := by
    change relation L _
    simp only [rel_inner d,Pi.zero_apply,inner_zero_left,implies_true]
  add_mem' := by
    intro x y hx hy
    change relation L x at hx
    change relation L y at hy
    change relation L _
    simp only [rel_inner d,Pi.add_apply,inner_add_left] at hx hy ⊢
    exact fun i ψ q => congrArg₂ (·+·) (hx i ψ q) (hy i ψ q)
  smul_mem' := by
    intro a x hx
    change relation L x at hx
    change relation L _
    simp only [rel_inner d,Pi.smul_apply,real_inner_smul_left] at hx ⊢
    exact fun i ψ q => congrArg (a*·) (hx i ψ q)

theorem graph_closed (d : Core L) : IsClosed (graph d : Set (Data n)) := by
  change IsClosed {X | relation L X}
  simp only [rel_inner d,ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun ψ => isClosed_iInter fun q => ?_
  exact isClosed_eq ((continuous_apply i.succ).inner continuous_const)
    ((continuous_apply i.castSucc).inner continuous_const)

instance graph_complete (d : Core L) : CompleteSpace (graph d) := by
  have := graph_closed d
  exact IsClosed.completeSpace_coe

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier

theorem graph_nearby (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (X : Data n) (q : relation (regularized γ ε χ n) X) :
    Nearby 2 (X 0) := by
  let J (j : ℕ) := (⟨min j (depth n),by omega⟩ : Fin (depth n + 1))
  let V (j : ℕ) (_ : ℝ) := X (J j)
  have y (j) (l : j < 0+depth n) (φ) (a : ContDiff ℝ ∞ φ) (b : HasCompactSupport φ) :
      (∫ x, V (j+1) 0 x * φ x) =
        ∫ x, V j 0 x * regularized γ ε χ n φ x := by
    let i : Fin (depth n) := ⟨j,by omega⟩
    have e : J (j+1) = i.succ := by apply Fin.ext; exact min_eq_left (by omega)
    have w : J j = i.castSucc := by apply Fin.ext; exact min_eq_left (by omega)
    unfold V
    rw [e,w]
    exact q i φ ⟨a,b⟩
  intro θ a
  have e : J 0 = 0 := by ext; simp [J]
  have r := finite_orders (V := V) (t := 0) p c nn 0 (depth n) y a
  unfold V at r
  rw [e] at r
  exact r

end KacLandau.Parabolic.Interior
end
