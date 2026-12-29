import KacLandau.Kernel

/-! # Converting the sum of angular second derivatives to Cartesian coordinates -/

noncomputable section
open Finset
namespace KacLandau

def pairOp (γ : ℝ) (z : Velocity) (p : Vec) (H : Mat) :=
  contract (diffusion γ z) H + 2 * dot (drift γ z) p

def jet (z : Velocity) (a b : Axis) (p : Vec) (H : Mat) :=
  form H (spin a b z).ofLp (spin a b z).ofLp / 4 +
    dot (spin a b (spin a b z)).ofLp p / 2

theorem exchange_four (q : Axis → Axis → Axis → Axis → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, q a b i j = ∑ i, ∑ j, ∑ a, ∑ b, q a b i j := by
  have e := Finset.sum_comm (s := univ) (t := univ)
    (f := fun (a b : Axis × Axis) => q a.1 a.2 b.1 b.2)
  simpa only [Fintype.sum_prod_type] using e

theorem exchange_three (q : Axis → Axis → Axis → ℝ) :
    ∑ a, ∑ b, ∑ i, q a b i = ∑ i, ∑ a, ∑ b, q a b i := by
  have e := Finset.sum_comm (s := univ) (t := univ)
    (f := fun (a : Axis × Axis) b => q a.1 a.2 b)
  simpa only [Fintype.sum_prod_type] using e

theorem sum_spin_form (z : Velocity) (H : Mat) :
    ∑ a, ∑ b, form H (spin a b z).ofLp (spin a b z).ofLp =
      2 * contract (transverse z) H := by
  unfold form contract outer
  rw [exchange_four]
  simp only [← mul_sum,spin_covariance]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem sum_spin_dot (z : Velocity) (p : Vec) :
    ∑ a, ∑ b, dot (spin a b (spin a b z)).ofLp p = -4 * dot z.ofLp p := by
  unfold dot
  rw [exchange_three]
  simp only [← sum_mul,spin_trace]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem jet_sum (γ : ℝ) (z : Velocity) (p : Vec) (H : Mat) :
    ∑ a, ∑ b, ‖z‖ ^ γ * jet z a b p H = pairOp γ z p H / 2 := by
  have e : contract (diffusion γ z) H = ‖z‖^γ * contract (transverse z) H := by
    simp only [contract,diffusion,mul_sum,mul_assoc]
  have r : dot (drift γ z) p = -2 * ‖z‖^γ * dot z.ofLp p := by
    simp only [dot,drift,mul_sum,mul_assoc]
  simp only [jet,← mul_sum,sum_add_distrib,← sum_div,sum_spin_dot,sum_spin_form,pairOp,e,r]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem expand_linear (K : Velocity →L[ℝ] E) (d : E →L[ℝ] ℝ) (v : Velocity) :
    d (K v) = dot v.ofLp (fun i => d (K (basis i))) := by
  exact (congrArg (fun u => d (K u)) (basis_sum v).symm).trans (by
    simp only [dot,map_sum,map_smul,smul_eq_mul])

theorem expand_bilinear (K : Velocity →L[ℝ] E) (d : E →L[ℝ] E →L[ℝ] ℝ) (v w : Velocity) :
    d (K v) (K w) = form (fun i j => d (K (basis i)) (K (basis j))) v.ofLp w.ofLp := by
  have e := congrArg₂ (fun a b => d (K a) (K b)) (basis_sum v).symm (basis_sum w).symm
  refine e.trans ?_
  simp only [form,contract,outer,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem jet_eval (K : Velocity →L[ℝ] E) (d : E →L[ℝ] ℝ) (D : E →L[ℝ] E →L[ℝ] ℝ)
    (z : Velocity) (a b : Axis) :
    D (K ((1/2:ℝ) • spin a b z)) (K ((1/2:ℝ) • spin a b z)) +
      d (K ((1/2:ℝ) • spin a b (spin a b z))) =
    jet z a b (fun i => d (K (basis i))) (fun i j => D (K (basis i)) (K (basis j))) := by
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  rw [expand_linear K d,expand_bilinear K D,jet]
  ring

end KacLandau
end
