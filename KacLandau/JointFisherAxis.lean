import KacLandau.JointFisherCompletion
import KacLandau.AppendixNextKernelTest

/-! # Cyclic constraint for the angular derivatives and their spatial derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (i j : Fin n)

def z (x : Config n) := x i - x j
def dz (k : Fin n) : ℝ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
def axis : Axis → Axis × Axis := ![(1,2),(2,0),(0,1)]
def v (f : Config n → ℝ) (a : Axis) := tangent (i,j,(axis a).1,(axis a).2) f

theorem orthogonal (f : Config n → ℝ) (x) :
    (∑ a, z i j x a * v i j f a x) = 0 := by
  simp only [Axis,Fin.sum_univ_three,v,show axis 0 = (1,2) by rfl,
    show axis 1 = (2,0) by rfl,show axis 2 = (0,1) by rfl,tangent,firstV,rel,spin,map_smul,map_sub,smul_eq_mul,z]
  ring

def L : Config n →L[ℝ] Velocity :=
  (ContinuousLinearMap.proj i : Config n →L[ℝ] Velocity) -
    (ContinuousLinearMap.proj j : Config n →L[ℝ] Velocity)

theorem L_apply (x : Config n) : L i j x = z i j x := rfl

theorem L_unit (k : Fin n) (c : Axis) :
    L i j (unit (k,c)) = dz i j k • basis c := by
  rw [L_apply,z,dz,sub_smul,unit]
  simp only [Pi.single_apply,eq_comm]
  split_ifs <;> simp

theorem dz_apply (x : Config n) (k : Fin n) (c a : Axis) :
    dir (unit (k,c)) (fun y => z i j y a) x = dz i j k * (if a = c then 1 else 0) := by
  let M := (EuclideanSpace.proj a : Velocity →L[ℝ] ℝ).comp (L i j)
  change fderiv ℝ M x _ = _
  rw [M.hasFDerivAt.fderiv]
  simp [M,L_unit]

theorem constraint (d : ContDiff ℝ 2 f) (x : Config n) (k : Fin n) (c : Axis) :
    (∑ a, z i j x a * dir (unit (k,c)) (v i j f a) x) = -(dz i j k * v i j f c x) := by
  let G (a : Axis) (y : Config n) := z i j y a * v i j f a y
  have b (a : Axis) : Differentiable ℝ (fun y => z i j y a) :=
    ((EuclideanSpace.proj a : Velocity →L[ℝ] ℝ).comp (L i j)).differentiable
  have r (a : Axis) : Differentiable ℝ (v i j f a) :=
    (Barrier.Entropy.Root.Uniqueness.tangent_diff _ d).differentiable (by decide)
  have e : dir (unit (k,c)) (fun y => ∑ a, G a y) x =
      ∑ a, dir (unit (k,c)) (G a) x := by
    unfold dir
    rw [fderiv_fun_sum (A := G) (fun a _ => ((b a).mul (r a)) x)]
    simp
  rw [show (fun y => ∑ a, G a y) = fun _ => 0 from funext (orthogonal i j f)] at e
  have t (a) : dir (unit (k,c)) (G a) x = _ := dir_mul _ _ (b a) (r a)
  simp only [t,dz_apply,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',Finset.mem_univ,
    ite_true,show dir (unit (k,c)) (fun _ => 0) x = 0 by simp [dir]] at e
  linarith

end JointFisher.Angular

end KacLandau
end
