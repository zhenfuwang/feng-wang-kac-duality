import KacLandau.HierarchyInsert
import KacLandau.HierarchyConvergence

/-! # All fourteen weak limits for fixed contracted tests

Every summand uses the weight of the coordinates actually present in
that summand. The setup includes the order-zero level and empty sums.
Tests vary with time and with the retained set, but not with N. -/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Scaling Term Compactness
variable {R : ℕ} {p q : Fin R} {s : Labels R}

def scale (N : ℕ) (C : Data R) : Data R := fun k u => Scaling.weight N u.card * C k u

theorem scale_eq (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q) (N : ℕ) (C : Data R) (i : Term) :
    rescale s.card N (termsOf p q s C) i = termsOf p q s (scale N C) i := by
  have a (t : Labels R) (l : t ⊆ s) : (insert p t).card = t.card + 1 :=
    card_insert_of_notMem (notMem_mono l hp)
  have b (t : Labels R) (l : t ⊆ s) : (insert p (insert q t)).card = t.card + 2 := by
    rw [card_insert_of_notMem (by simp [d,notMem_mono l hp]),
      card_insert_of_notMem (notMem_mono l hq)]
  have e (u : Labels R) (j : Fin R) (hj : j ∈ u) : (u.erase j).card + 1 = u.card :=
    card_erase_add_one hj
  have l (u : Labels R) (j : Fin R) (hj : j ∈ u) : (u.erase j).card = u.card - 1 :=
    card_erase_of_mem hj
  have A (i) : (insert p (s.erase i)).card = (s.erase i).card + 1 := a _ (erase_subset i _)
  have B (i) : (insert p (insert q (s.erase i))).card = (s.erase i).card + 2 :=
    b _ (erase_subset i _)
  have D (i j) : (insert p ((s.erase i).erase j)).card = ((s.erase i).erase j).card + 1 :=
    a _ ((erase_subset j _).trans (erase_subset i _))
  have E (i j) : (insert p (insert q ((s.erase i).erase j))).card =
      ((s.erase i).erase j).card + 2 := b _ ((erase_subset j _).trans (erase_subset i _))
  cases i <;> simp only [rescale,level,termsOf,inner,outer,keep,drop,shift,one,two,down,
    scale,← mul_div_assoc,mul_sum,mul_add,A,B,D,E,a s Subset.rfl,b s Subset.rfl]
  all_goals try apply congrArg (· / (2:ℝ))
  all_goals refine sum_congr rfl fun i hi => ?_
  all_goals try refine sum_congr rfl fun j hj => ?_
  all_goals
    first
    | rw [e _ _ hi]
    | rw [l _ _ hi,l _ _ hj]
    | rw [l _ _ hi]
    | skip
  all_goals
    congr 2
    have := e _ _ hi
    try have := e _ _ hj
  all_goals omega

theorem continuous (p q : Fin R) (s : Labels R) (i : Term) :
    Continuous (fun M : Data R => termsOf p q s M i) := by
  cases i <;> simp only [termsOf,inner,outer,keep,drop,shift,one,two,down] <;> fun_prop

abbrev Fields (R : ℕ) := Kind R → ∀ u : Labels R, ℝ → Config u.card → ℝ

def table (f : Curve) (T : ℝ) (G : Fields R) (C : Levels) : Data R :=
  fun k u => ∫ t in Set.Icc 0 T, Compactness.timePair f (C u.card) (G k u) t

def unscaled (f : Curve) (Φ : Family) (N : ℕ) : Levels :=
  fun n t => projected (f t).prob (Φ N t) n

theorem scale_table (f : Curve) (T : ℝ) (G : Fields R) (Φ : Family) (N : ℕ) :
    scale N (table f T G (unscaled f Φ N)) =
      table f T G (fun n => Compactness.scaled f Φ n N) := by
  funext k u
  simp only [scale,table,unscaled,Compactness.timePair,Compactness.scaled,mul_assoc,integral_const_mul]

variable {f : Curve} {T : ℝ} {Φ : Family} {σ : ℕ → ℕ} {v : Levels}

def Admissible (f : Curve) (T : ℝ) (G : Fields R) : Prop :=
  ∀ k u, MixedTest (volume.restrict (Set.Icc 0 T)) volume (lift f (G k u))

theorem term_limit (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (w : TestsLimit f T Φ σ v) {G : Fields R} (g : Admissible f T G) (i : Term) :
    Tendsto (fun j => rescale s.card (σ j)
      (termsOf p q s (table f T G (unscaled f Φ (σ j)))) i) atTop
        (𝓝 (termsOf p q s (table f T G v) i)) := by
  have t : Tendsto (fun j => table f T G (fun n => Compactness.scaled f Φ n (σ j)))
      atTop (𝓝 (table f T G v)) :=
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun u => w _ _ (g k u)
  simp_rw [scale_eq hp hq d,scale_table]
  exact ((continuous p q s i).tendsto _).comp t

theorem sum_limit (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (grows : StrictMono σ) (w : TestsLimit f T Φ σ v)
    {G : Fields R} (g : Admissible f T G) :
    Tendsto (fun j => Scaling.weight (σ j) s.card * tested s.card (σ j)
      (termsOf p q s (table f T G (unscaled f Φ (σ j))))) atTop
        (𝓝 (limiting s.card (termsOf p q s (table f T G v)))) :=
  tested_limit grows.tendsto_atTop s.card (term_limit hp hq d w g)

end KacLandau.Hierarchy.Rows
end
