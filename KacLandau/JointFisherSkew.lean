import KacLandau.JointFisherSign

/-! # Commutators of rotation generators and Cartesian derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (l : Label n) {g : Config n → ℝ} {x : Config n}

def B : Config n →L[ℝ] Config n :=
  (kick l.1 l.2.1).comp ((1/2:ℝ) • ((spinCLM l.2.2.1 l.2.2.2).comp (L l.1 l.2.1)))

theorem B_apply (y : Config n) : B l y = firstV l y := rfl

theorem entry (r s : Index n) :
    coord r (B l (unit s)) =
      dz l.1 l.2.1 r.1 * (1/2) * dz l.1 l.2.1 s.1 *
        ((if l.2.2.1 = s.2 then 1 else 0) * (if r.2 = l.2.2.2 then 1 else 0) -
          (if l.2.2.2 = s.2 then 1 else 0) * (if r.2 = l.2.2.1 then 1 else 0)) := by
  have e (y : Velocity) : coord r (kick l.1 l.2.1 y) =
      dz l.1 l.2.1 r.1 * y r.2 := by
    rw [coord_apply,kick_apply,dz]
    split_ifs <;> simp
  rcases s with ⟨k,c⟩
  change coord r (kick l.1 l.2.1 ((1/2:ℝ) • spin l.2.2.1 l.2.2.2
    (L l.1 l.2.1 (unit (k,c))))) = _
  rw [e,L_unit,spin_smul]
  simp only [PiLp.smul_apply,smul_eq_mul,spin_apply,basis_apply]
  ring

theorem skew (r s : Index n) : coord r (B l (unit s)) = -coord s (B l (unit r)) := by
  simp only [entry,eq_comm]
  ring

theorem skew_sum (A C : Config n →L[ℝ] ℝ) :
    (∑ r, A (B l (unit r)) * C (unit r)) = -∑ r, A (unit r) * C (B l (unit r)) := by
  have e (D : Config n →L[ℝ] ℝ) (r : Index n) :
      D (B l (unit r)) = ∑ s, coord s (B l (unit r)) * D (unit s) := by
    exact (congrArg D (expansion (B l (unit r))).symm).trans (by simp [map_sum])
  simp_rw [e A,e C,sum_mul,mul_sum]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [skew l]
  ring

theorem commute (d : ContDiffAt ℝ 2 f x) (u : Config n) :
    dir u (tangent l f) x =
      tangent l (dir u f) x + fderiv ℝ f x (B l u) := by
  have b := ((d.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  unfold tangent dir
  change fderiv ℝ (fun y => fderiv ℝ f y (B l y)) x u = _
  rw [(b.clm_apply (B l).hasFDerivAt).fderiv,
    (b.clm_apply (hasFDerivAt_const u x)).fderiv]
  simp [B_apply,d.isSymmSndFDerivAt (by simp) u,add_comm]

end JointFisher.Angular

end KacLandau
end
