import KacLandau.HierarchyChargeTensorBlock

/-! # Product evolution cancels the interior terms of the adjoint -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

variable {A : Index n → Index n → ℝ → Config n → ℝ}
    {B : Index n → ℝ → Config n → ℝ} {W Q : ℝ × Config n → ℝ}

open Transport

theorem Transport.hess_block (x : Config n)
    (matrix : ∀ i j : Index n, A i j t x =
      if i.1 = j.1 then aBar γ P.val (x i.1) i.2 j.2 else 0) :
    hessTest basisAt A W (t,x) =
      ∑ i, ∑ j, ∑ l, aBar γ P.val (x i) j l *
        dd (axis i l) (axis i j) (fun y => W (t,y)) x := by
  simp only [hessTest,Fintype.sum_prod_type,matrix,basisAt,ite_mul,zero_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq,Finset.mem_univ,ite_true]

theorem tensor_transport (h : SmoothSolution γ M f a) (ht : 0 < t)
    (hp : ∀ y, 0 < f t y) (k : ℕ) (α θ : ℝ) (x : Config n)
    (matrix : ∀ i j : Index n, A i j t x =
      if i.1 = j.1 then aBar γ (f t).val (x i.1) i.2 j.2 else 0)
    (drift : divB basisAt B (t,x) = ∑ i, cBar γ (f t).val (x i))
    (weight : ∀ y, W (t,y) = α * cutoff k y * (f t).tensor n y)
    (time : Q (t,x) = θ * cutoff k x * (f t).tensor n x +
      α * cutoff k x * tensorDot n (f t).val (a t) x) :
    hessTest basisAt A W (t,x) - W (t,x) * divB basisAt B (t,x) - Q (t,x) =
      (f t).tensor n x * (α * (∑ i, ∑ j, ∑ l, Transport.error γ k (f t) i j l x) -
        θ * cutoff k x) := by
  have r : (fun y => W (t,y)) = Wt (n := n) α k (f t) := funext weight
  have e : tensorDot n (f t).val (a t) x =
      ∑ i, Transport.rest (f t) i x * landau γ (f t).val (x i) := by
    simp only [tensorDot,Transport.rest,h.equation t ht]
  rw [hess_block x matrix,r,weight,drift,time,e]
  simp only [Transport.block (h.spatial ht) hp,sum_add_distrib,← mul_sum,Wt]
  ring

end KacLandau.Hierarchy.Exchange
end
