import KacLandau.JointFisherPower
import KacLandau.AppendixNextVolume

/-! # Sign of the angular part of the full Fisher dissipation for moderately soft and hard interactions -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (i j : Fin n)

def weighted (γ : ℝ) (l : Label n) (f : Config n → ℝ) (x : Config n) :=
  power l.1 l.2.1 γ x * tangent l f x

def form (g h : Config n → ℝ) (x : Config n) :=
  ∑ r : Index n, dir (unit r) g x * dir (unit r) h x

def loss (γ : ℝ) (l : Label n) (f : Config n → ℝ) :=
  form (tangent l f) (weighted γ l f)

theorem reverse (f : Config n → ℝ) (a b : Axis) :
    tangent (i,j,b,a) f = fun y => -tangent (i,j,a,b) f y := by
  funext y
  simp only [tangent,firstV,spin,rel,map_smul,map_sub,smul_eq_mul]
  ring

theorem loss_flip (γ : ℝ) (f : Config n → ℝ) (x : Config n) (a b : Axis) :
    loss γ (i,j,b,a) f x = loss γ (i,j,a,b) f x := by
  unfold loss weighted
  simp only [form,reverse i j f a b,mul_neg,dir,fderiv_fun_neg,
    _root_.neg_apply,neg_mul,neg_neg]

theorem loss_same (γ : ℝ) (f : Config n → ℝ) (x : Config n) (a : Axis) :
    loss γ (i,j,a,a) f x = 0 := by
  unfold loss tangent
  simp [form,dir,firstV]

theorem sign_pair (lo : -2 ≤ γ) (hi : γ ≤ 2) (d : ContDiff ℝ 2 f)
    {x : Config n} (e : i ≠ j → z i j x ≠ 0) :
    0 ≤ ∑ a : Axis, ∑ b : Axis, loss γ (i,j,a,b) f x := by
  by_cases t : i = j
  · subst j; unfold loss tangent; simp [form,dir,firstV]
  let E (a : Axis) := loss γ (i,j,(axis a).1,(axis a).2) f x
  have h : 0 ≤ ∑ a, E a := by
    simp only [E,loss,form,Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_nonneg fun k _ => ?_
    rw [sum_comm]
    exact three i j lo hi d (e t) k
  simp only [Axis,Fin.sum_univ_three,E,loss_same,show axis 0 = (1,2) by rfl,
    show axis 1 = (2,0) by rfl,show axis 2 = (0,1) by rfl] at h ⊢
  linarith only [h,loss_flip i j γ f x 0 1,loss_flip i j γ f x 1 2,loss_flip i j γ f x 2 0]

theorem loss_nonneg (lo : -2 ≤ γ) (hi : γ ≤ 2) (d : ContDiff ℝ 2 f) :
    ∀ᵐ x, 0 ≤ ∑ l : Label n, loss γ l f x := by
  filter_upwards [Barrier.Entropy.Root.Uniqueness.separate n] with x hx
  rw [Fintype.sum_prod_type]
  refine sum_nonneg fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_nonneg fun b _ => ?_
  rw [Fintype.sum_prod_type]
  exact sign_pair a b lo hi d (fun h => norm_pos_iff.mp (hx (a,b,0,0) h))

end JointFisher.Angular

end KacLandau
end
