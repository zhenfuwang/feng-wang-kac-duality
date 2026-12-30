import KacLandau.HierarchyDirectVector

/-! # Integration by parts for the exchange operator, including Coulomb -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}

variable (s : Section γ P u)
include s

theorem Section.row (x : Velocity) (i : Axis) :
    (∫ y, ∑ j, diffusion γ (x-y) i j * full P u y j ∂P.prob) =
      bBar γ (weighted P u) x i := by
  have a (j) := (s.ref.ma i j).int' (s.profile.rap_dx j) x
  rw [PDF.expect,← s.profile.divA]
  simp only [mul_sum,dA,convolve_eq]
  have h (j : Axis) (y : Velocity) :
      P y * (diffusion γ (x-y) i j * full P u y j) =
        diffusion γ (x-y) i j * dx j (weighted P u) y := by
    have m := (s.pos y).ne'
    unfold full weighted
    field_simp
  simp only [h]
  exact integral_finsetSum univ (fun j _ => a j)

theorem Section.cross_row (D : Velocity → Vec) (x : Velocity) :
    (∫ y, cross γ D (full P u) (x,y) ∂P.prob) =
      dot (bBar γ (weighted P u) x) (D x) := by
  have a (i j) : Integrable (fun y => diffusion γ (x-y) i j * full P u y j) P.prob := by
    obtain ⟨C,h⟩ := (s.total j).2.exists_bound_of_continuous (s.total j).1
    exact ((s.ref.ma i j).inner_int s.ref.rap x).mul_bdd (s.total j).1.aestronglyMeasurable
      (ae_of_all _ h)
  have l (y) : cross γ D (full P u) (x,y) =
      ∑ i, (∑ j, diffusion γ (x-y) i j * full P u y j) * D x i := by
    simp only [cross,form,KacLandau.outer,contract,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [l,dot]
  rw [integral_finsetSum _ fun i _ => (integrable_finsetSum univ (fun j _ => a i j)).mul_const _]
  simp only [integral_mul_const,s.row]

theorem Section.push_row (D : Velocity → Vec) (x : Velocity) :
    (∫ y, push γ D u (x,y) ∂P.prob) =
      dot (bBar γ (weighted P u) x) (D x) := by
  have e (y) : P y * push γ D u (x,y) =
      ∑ i, (drift γ (x-y) i * weighted P u y) * D x i := by
    simp only [push,weighted,dot,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [PDF.expect]
  simp only [e,dot,bBar,convolve_eq]
  rw [integral_finsetSum _ (fun i _ => ((s.ref.mb i).int' s.profile.rap x).mul_const _)]
  simp only [integral_mul_const]

theorem Section.transfer {D : Velocity → Vec} (d : small D) :
    (∫ z, push γ D u z ∂P.prob.prod P.prob) =
      ∫ z, cross γ D (full P u) z ∂P.prob.prod P.prob := by
  rw [integral_prod _ (s.push_int d),integral_prod _ (cross_int s.ref d s.total)]
  simp only [s.push_row,s.cross_row]

theorem Section.divergence :
    (∫ x, u x * cBar γ (weighted P u) x ∂P.prob) =
      -∫ z, cross γ (full P u) (full P u) z ∂P.prob.prod P.prob := by
  let q := weighted P u
  have a := s.profile
  have l (i : Axis) : Growth (dx i (fun x => bBar γ q x i)) := by
    rw [a.dx_b]; exact a.gdb i i
  have y (i : Axis) := ibp' i a.diff (a.db i) a.rap (a.rap_dx i) (a.gb i) (l i)
  have o (x) : P x * (u x * cBar γ q x) =
      ∑ i, q x * dx i (fun y => bBar γ q y i) x := by
    rw [← mul_sum,a.divB,← mul_assoc]
    rfl
  have k (x) : P x * dot (bBar γ q x) (full P u x) =
      ∑ i, dx i q x * bBar γ q x i := by
    have p := (s.pos x).ne'
    rw [dot,mul_sum]
    exact sum_congr rfl fun i _ => by unfold full q weighted; field_simp
  rw [integral_prod _ (cross_int s.ref s.total s.total)]
  simp only [s.cross_row,PDF.expect]
  change (∫ x, P x * (u x * cBar γ q x)) = -∫ x, P x * dot (bBar γ q x) (full P u x)
  simp only [o,k]
  rw [integral_finsetSum _ (fun i _ => (a.rap.mul_growth (l i)).integrable),
    integral_finsetSum _ (fun i _ => ((a.rap_dx i).mul_growth (a.gb i)).integrable),← sum_neg_distrib]
  exact sum_congr rfl fun i _ => y i

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
