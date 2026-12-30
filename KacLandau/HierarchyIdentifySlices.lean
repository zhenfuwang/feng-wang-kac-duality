import KacLandau.HierarchyIdentifyMixed

/-! # Spatial product slices and the two-variable test -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

def quotient (P : PDF Velocity) (g : Factors (n+1)) (x : Config (n+1)) :=
  product g x / P.tensor (n+1) x

def rest (g : Factors (n+1)) (i : Fin (n+1)) (x : Config n) :=
  ∏ j, g (i.succAbove j) (x j)

def part (P : PDF Velocity) (g : Factors (n+1)) (i : Fin (n+1)) (x : Config n)
    (v : Velocity) := (rest g i x / P.tensor n x) * g i v

theorem tensor_pos (h : ∀ y, 0 < P y) (x : Config n) : 0 < P.tensor n x := by
  rw [PDF.tensor_apply]
  exact Finset.prod_pos fun _ _ => h _

theorem tensor_part (P : PDF Velocity) (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    P.tensor (n+1) (i.insertNth v x) = P v * P.tensor n x := by
  rw [PDF.tensor_apply,Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,PDF.tensor_apply]

theorem product_part (g : Factors (n+1)) (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    product g (i.insertNth v x) = g i v * rest g i x := by
  unfold product
  simp only
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,rest]

theorem part_eq (h : ∀ y, 0 < P y) (g : Factors (n+1)) (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    P v * quotient P g (i.insertNth v x) = part P g i x v := by
  rw [quotient,product_part,tensor_part,part]
  have a := (tensor_pos h x).ne'
  have l := (h v).ne'
  field_simp

theorem part_profile (s : Spatial γ P.val) (m : ∀ j, Profile (g j).val)
    (k : ∀ j, HasCompactSupport (g j).val) (i : Fin (n+1)) (x : Config n) :
    Spatial γ (part P g i x) :=
  ⟨Trace.profile_compact (contDiff_const.mul (m i).smooth) (k i).mul_left,s.lower,s.upper⟩

theorem prod_compact {g : Factors n} (k : ∀ j, HasCompactSupport (g j).val) :
    HasCompactSupport (product g).val := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => (k i).isCompact) ?_
  intro x hx
  by_contra ne
  exact hx (fun i _ => subset_tsupport _ (fun z => ne (prod_eq_zero (Finset.mem_univ i) z)))

theorem quotient_bound (s : Profile P.val) (h : ∀ y, 0 < P y)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val) :
    Measurable (quotient P g) ∧ ∃ B, ∀ x, |quotient P g x| ≤ B := by
  have c : Continuous (quotient P g) := (product_smooth _ m).continuous.div
    (s.tensor_smooth _).continuous (fun x => (tensor_pos h x).ne')
  have a : HasCompactSupport (quotient P g) := by
    unfold quotient
    simp only [div_eq_mul_inv]
    exact (prod_compact k).mul_right
  obtain ⟨B,b⟩ := a.exists_bound_of_continuous c
  exact ⟨c.measurable,B,fun x => (Real.norm_eq_abs _).symm.le.trans (b x)⟩

theorem bounded_mem {u : Config n → ℝ} (m : Measurable u) (b : ∃ B, ∀ x, |u x| ≤ B)
    (P : PDF Velocity) : MemLp u 2 (law n P.prob) := by
  obtain ⟨B,x⟩ := b
  exact MemLp.of_bound m.aestronglyMeasurable B (ae_of_all _ fun y =>
    (Real.norm_eq_abs _).le.trans (x y))

end KacLandau.Hierarchy.Exchange.Identify
end
