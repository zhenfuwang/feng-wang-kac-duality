import KacLandau.HierarchyDirectCancel

/-! # Direct nonnegativity by interchanging the two velocities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}

def diagonal (γ : ℝ) (D : Velocity → Vec) (z : Velocity × Velocity) :=
  form (diffusion γ (z.1 - z.2)) (D z.1) (D z.1)

theorem diagonal_int {D : Velocity → Vec} (p : Spatial γ P.val) (d : small D) :
    Integrable (diagonal γ D) (P.prob.prod P.prob) := by
  unfold diagonal form contract KacLandau.outer
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  obtain ⟨C,h⟩ := (show HasCompactSupport (fun x => D x i * D x j) from (d i).2.mul_right).exists_bound_of_continuous
    ((d i).1.mul (d j).1)
  have m := (p.ma i j).pair p.rap (growth_const 1)
  simp only [mul_one] at m
  exact m.mul_bdd (((d i).1.mul (d j).1).comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun z => h z.1)

theorem diagonal_row (p : Spatial γ P.val) (D : Velocity → Vec) (x : Velocity) :
    (∫ y, diagonal γ D (x,y) ∂P.prob) = form (aBar γ P.val x) (D x) (D x) := by
  have h (i j) := ((p.ma i j).inner_int p.rap x).mul_const (D x i * D x j)
  simp only [diagonal,form,contract,KacLandau.outer]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ (fun j _ => h i j))]
  simp only [integral_finsetSum _ (fun j _ => h _ j),integral_mul_const,PDF.expect,aBar,convolve_eq]
  simp only [mul_comm (P _)]

theorem young {D : Velocity → Vec} (p : Spatial γ P.val) (d : small D) :
    (∫ z, cross γ D D z ∂P.prob.prod P.prob) ≤
      ∫ x, form (aBar γ P.val x) (D x) (D x) ∂P.prob := by
  let μ := P.prob.prod P.prob
  have m : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  have i := diagonal_int p d
  have j : Integrable (fun z => diagonal γ D z.swap) (P.prob.prod P.prob) :=
    m.integrable_comp_of_integrable i
  have e := integral_mono ((cross_int p d d).const_mul 2)
    (i.fun_add j) (fun z => by
      have l : diffusion γ (z.2-z.1) = diffusion γ (z.1-z.2) := by
        funext i j
        rw [← neg_sub, diffusion_neg]
      simp only [diagonal,cross,Prod.fst_swap,Prod.snd_swap,l]
      have h := diffusion_young γ (z.1-z.2) (D z.2) (D z.1)
      rwa [add_comm])
  rw [integral_const_mul,integral_add i j,mp_int m i,integral_prod _ i] at e
  simp only [diagonal_row p] at e
  linarith only [e]

theorem section_sign (s : Section γ P u) (b : Velocity → ℝ) :
    0 ≤ (∫ x, form (aBar γ P.val x) (grad u x) (grad u x) ∂P.prob) +
      ((∫ x, u x * cBar γ (weighted P u) x ∂P.prob) +
        (∫ z, kernelPair (rest γ P b) u z ∂P.prob.prod P.prob)) := by
  rw [cancel s b,← sub_eq_add_neg]
  exact sub_nonneg.mpr (young s.ref s.gradient)

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
