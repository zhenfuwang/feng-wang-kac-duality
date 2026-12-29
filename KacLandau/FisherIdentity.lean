import KacLandau.FisherCalc

/-! # Evolution identity before integration by parts -/

noncomputable section
open Finset
namespace KacLandau

def dHess (f : Velocity → ℝ) (v : Velocity) (k : Axis) : Mat :=
  fun i j => dx k (fun x => hess f x i j) v

theorem Spatial.dx_landau {γ : ℝ} {f : Velocity → ℝ} (s : Spatial γ f) (a : Third f)
    (v : Velocity) (k : Axis) :
    dx k (landau γ f) v =
      contract (aBar γ f v) (dHess f v k) + contract (dA γ f v k) (hess f v) -
      (cBar γ f v * dx k f v + f v * dx k (cBar γ f) v) := by
  let h (i j : Axis) (x : Velocity) := aBar γ f x i j * hess f x i j
  have d (i j) : Differentiable ℝ (h i j) := (s.da i j).mul (a.hess_diff i j)
  have e (i) : Differentiable ℝ (fun x => ∑ j, h i j x) :=
    Differentiable.fun_sum (A := h i) fun j _ => d i j
  rw [show landau γ f = _ from funext s.nondiv]
  erw [dx_sub _ _
    (Differentiable.fun_sum (u := univ) (A := fun i x => ∑ j, h i j x) fun i _ => e i)
    (s.dc.fun_mul s.diff),dx_mul _ _ s.dc s.diff]
  congr 1
  rw [dx_sum _ _ univ (h := fun i x => ∑ j, h i j x) (fun i _ => e i),contract,contract,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [dx_sum _ _ univ (h := h i) (fun j _ => d _ _),← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold h dHess
  rw [dx_mul _ _ (s.da i j) (a.hess_diff i j),s.dx_a,mul_comm (hess f v i j)]

namespace Offset

variable (b : Offset) (γ : ℝ) (P : PDF Velocity) (v : Velocity)

def loss (v : Velocity) := ∑ k, form (aBar γ P.val v) (b.H P v k) (b.H P v k)
def stretch (v : Velocity) := ∑ k, 2 * b.p P k v * contract (dA γ P.val v k) (hess P.val v)
def react (v : Velocity) := ∑ k, b.p P k v * dx k (cBar γ P.val) v

theorem contract_sum {ι : Type*} (s : Finset ι) (A : Mat) (F : ι → Mat) :
    contract A (fun i j => ∑ k ∈ s, F k i j) = ∑ k ∈ s, contract A (F k) := by
  simp only [contract,mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem contract_sub (A F G : Mat) :
    contract A (fun i j => F i j - G i j) = contract A F - contract A G := by
  simp only [contract,mul_sub,sum_sub_distrib]

theorem contract_add (A F G : Mat) :
    contract A (fun i j => F i j + G i j) = contract A F + contract A G := by
  simp only [contract,mul_add,sum_add_distrib]

theorem contract_scale (A F : Mat) (c : ℝ) :
    contract A (fun i j => c * F i j) = c * contract A F := by
  simp only [contract,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {γ P}

theorem contract_e (a : Third P.val) (A : Mat) :
    contract A (second (b.e P) v) =
      (∑ k, 2 * b.p P k v * contract A (dHess P.val v k)) -
      b.S P v * contract A (hess P.val v) +
      2 * b.g P v * ∑ k, form A (b.H P v k) (b.H P v k) := by
  have e : second (b.e P) v =
      fun i j => ((∑ k, 2 * b.p P k v * dHess P.val v k i j) -
        b.S P v * hess P.val v i j) +
        ∑ k, 2 * b.g P v * outer (b.H P v k) (b.H P v k) i j := by
    funext i j
    rw [second,b.dx_dx_e v i j a,b.de_eq]
    apply congrArg₂ (· + ·) rfl
    apply sum_congr rfl
    intro k _
    simp only [outer, ← mul_assoc,b.H_symm v i k a.toProfile,b.H_symm v j k a.toProfile]
  rw [e,contract_add A
    (fun i j => (∑ k, 2 * b.p P k v * dHess P.val v k i j) - b.S P v * hess P.val v i j)
    (fun i j => ∑ k, 2 * b.g P v * outer (b.H P v k) (b.H P v k) i j),
    contract_sub A (fun i j => ∑ k, 2 * b.p P k v * dHess P.val v k i j)
      (fun i j => b.S P v * hess P.val v i j),
    contract_sum univ A (fun k i j => 2 * b.p P k v * dHess P.val v k i j),
    contract_sum univ A (fun k i j => 2 * b.g P v * outer (b.H P v k) (b.H P v k) i j),
    contract_scale A (hess P.val v)]
  simp only [contract_scale A (dHess P.val v _),contract_scale A (outer _ _),form,mul_sum]

theorem evo (a : Third P.val) (s : Spatial γ P.val) :
    b.de P (landau γ P.val) v =
      contract (aBar γ P.val v) (second (b.e P) v) - 2 * b.g P v * b.loss γ P v +
      b.stretch γ P v - 2 * P v * b.react γ P v -
      cBar γ P.val v * (2 * b.g P v - P v) * b.S P v := by
  have d : (∑ k, 2 * b.p P k v * (cBar γ P.val v * dx k P.val v +
      P v * dx k (cBar γ P.val) v)) =
      2 * cBar γ P.val v * b.e P v + 2 * P v * b.react γ P v := by
    rw [← b.sum_p P v,react,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [b.de_eq, b.contract_e v a, s.nondiv]
  simp only [s.dx_landau a,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,loss,stretch]
  simp only [mul_add,sum_add_distrib] at d
  rw [d,e]
  ring

end Offset
end KacLandau
end
