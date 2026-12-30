import KacLandau.HierarchyDirectParts

/-! # Cancellation of the two score terms with the ordered kernel -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}

def rest (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ) (z : Velocity × Velocity) :=
  first P b z - directedRatio γ P z - directedKernel γ P b z

def kernelPair (V : Velocity × Velocity → ℝ) (u : Velocity → ℝ) (z : Velocity × Velocity) :=
  V z * (u z.1 * u z.2)

theorem split_score (s : Section γ P u) (b : Velocity → ℝ) (z : Velocity × Velocity) :
    kernelPair (rest γ P b) u z =
      push γ (logTerm P u) u z + push γ (logTerm P u) u z.swap -
        cross γ (logTerm P u) (logTerm P u) z := by
  rcases z with ⟨x,y⟩
  let a (x : Velocity) : Vec := fun i => grad P.val x i / P x
  let A := diffusion γ (x-y)
  have f : cross γ (logTerm P u) (logTerm P u) (x,y) =
      form A (a x) (a y) * (u x * u y) := by
    simp only [cross,form,contract,KacLandau.outer,sum_mul,A,a,logTerm,grad]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have l : push γ (logTerm P u) u (x,y) + push γ (logTerm P u) u (y,x) =
      dot (drift γ (x-y)) (fun i => a x i - a y i) * (u x * u y) := by
    simp only [push,dot,sum_mul,← sum_add_distrib,a,grad,logTerm]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_sub x y,drift_neg]
    ring
  have h : rest γ P b (x,y) =
      dot (drift γ (x-y)) (fun i => a x i - a y i) - form A (a x) (a y) := by
    unfold rest first directedKernel
    rw [ratio_expansion _ P x y (s.pos _).ne' (s.pos _).ne']
    simp only [Prod.swap_prod_mk,A,a]
    ring
  simp only [kernelPair,h,f,Prod.swap_prod_mk,l,sub_mul]

theorem swap_cross (γ : ℝ) (D E : Velocity → Vec) (z : Velocity × Velocity) :
    cross γ D E z.swap = cross γ E D z := by
  have a : diffusion γ (z.2-z.1) = diffusion γ (z.1-z.2) := by
    funext i j
    rw [← neg_sub, diffusion_neg]
  simp only [cross,Prod.fst_swap,Prod.snd_swap,a]
  exact diffusion_form_symm _ _ _ _

theorem square (s : Section γ P u) (z : Velocity × Velocity) :
    let S := logTerm P u
    let R := full P u
    (-cross γ R R z + (cross γ S R z + cross γ R S z - cross γ S S z)) =
      -cross γ (grad u) (grad u) z := by
  simp only [cross,form,contract,KacLandau.outer,← sum_neg_distrib,← sum_add_distrib,
    ← sum_sub_distrib,s.rule]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 700000 in
theorem cancel (s : Section γ P u) (b : Velocity → ℝ) :
    (∫ x, u x * cBar γ (weighted P u) x ∂P.prob) +
      (∫ z, kernelPair (rest γ P b) u z ∂P.prob.prod P.prob) =
      -∫ z, cross γ (grad u) (grad u) z ∂P.prob.prod P.prob := by
  let S := logTerm P u
  let R := full P u
  let μ := P.prob.prod P.prob
  have mp : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  have i := s.push_int s.log
  have j := mp.integrable_comp_of_integrable i
  have x := cross_int s.ref s.log s.total
  have y := cross_int s.ref s.total s.log
  have z := cross_int s.ref s.log s.log
  have w := cross_int s.ref s.total s.total
  have a : (∫ z, cross γ S R z ∂μ) = ∫ z, cross γ R S z ∂μ := by
    rw [← mp_int mp x]
    simp only [swap_cross,S,R,μ]
  have t : (∫ z, kernelPair (rest γ P b) u z ∂μ) =
      (∫ z, cross γ S R z ∂μ) + (∫ z, cross γ R S z ∂μ) - ∫ z, cross γ S S z ∂μ := by
    simp only [split_score s,S,R,μ] at a ⊢
    unfold μ at j mp
    have v : Integrable (fun z => push γ (logTerm P u) u z.swap) (P.prob.prod P.prob) := j
    have d : Integrable (fun z => push γ (logTerm P u) u z + push γ (logTerm P u) u z.swap) (P.prob.prod P.prob) := i.add v
    rw [integral_sub d z, integral_add i v,mp_int mp i,s.transfer s.log,← a]
  unfold μ S R at t
  rw [s.divergence,t,← integral_neg,← integral_neg,
    ← integral_add x y,← integral_sub (f := fun z => cross γ (logTerm P u) (full P u) z + cross γ (full P u) (logTerm P u) z) (x.add y) z]
  rw [← integral_add (g := fun z => cross γ S R z + cross γ R S z - cross γ S S z)
    (f := fun z => -cross γ R R z) w.neg ((x.add y).sub z)]
  exact integral_congr_ae (ae_of_all _ (square s))

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
