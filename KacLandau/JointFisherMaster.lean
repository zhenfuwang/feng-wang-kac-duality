import KacLandau.JointFisherFlux

/-! # Pointwise Fisher first variation along the Cartesian master generator -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (l : Label n) {g : Config n → ℝ} {x : Config n}

def flux (γ : ℝ) (l : Label n) (f : Config n → ℝ) :=
  variation (potential f) (weighted γ l f)

theorem flux_diff (γ : ℝ) (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) (h : rel l x ≠ 0) :
    ContDiffAt ℝ 1 (flux γ l f) x := by
  have k {u : Config n → ℝ} (c : ContDiffAt ℝ 2 u x) (r : Index n) :
      ContDiffAt ℝ 1 (dir (unit r) u) x :=
    (c.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have a : ContDiffAt ℝ 2 (potential f) x := ((log_diff d p).of_le (by decide)).contDiffAt
  have b := weighted_diff l γ d h
  exact (contDiffAt_const.mul (ContDiffAt.sum fun r _ => (k a r).mul (k b r))).sub
    ((ContDiffAt.sum fun r _ => (k a r).mul (k a r)).mul (b.of_le (by decide)))

theorem separate (γ : ℝ) (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) (h : l.1 ≠ l.2.1 → rel l x ≠ 0) :
    DifferentiableAt ℝ (tangent l (weighted γ l f)) x ∧
    variation (potential f) (tangent l (weighted γ l f)) x =
      tangent l (flux γ l f) x - 2 * (f x * loss γ l (potential f) x) := by
  by_cases b : l.1 = l.2.1
  · have t (g : Config n → ℝ) : tangent l g = fun _ => 0 := by
      funext; simp [tangent,firstV,b]
    simp [loss,variation,form,t,dir]
  have r := weighted_diff l γ d (h b)
  have a : ContDiffAt ℝ 2 (potential f) x := ((log_diff d p).of_le (by decide)).contDiffAt
  refine ⟨((r.fderiv_right (m := 1) (by norm_num)).clm_apply
    (B l).contDiff.contDiffAt).differentiableAt (by decide),?_⟩
  unfold flux
  rw [tangent_variation l a r,loss_eq l γ d p (h b),add_sub_cancel_right]

theorem variation_sum (g : Label n → Config n → ℝ) (h : ∀ l, DifferentiableAt ℝ (g l) x) :
    variation f (fun y => (∑ l, g l y) / (n : ℝ)) x =
      (∑ l, variation f (g l) x) / n := by
  have j (r : Index n) :
      dir (unit r) (fun y => (∑ l, g l y) / (n : ℝ)) x =
        (∑ l, dir (unit r) (g l) x) / n := by
    unfold dir
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const (DifferentiableAt.fun_sum fun l _ => h l),
      fderiv_fun_sum (A := g) (fun l _ => h l)]
    simp [mul_comm]
  simp only [variation,j,form,mul_div_assoc',← sum_div,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := univ) (f := fun (r : Index n) (l : Label n) =>
    2 * (dir (unit r) f x * dir (unit r) (g l) x)),sub_div]

theorem master_variation (γ : ℝ) (d : ContDiff ℝ 3 f) (p : ∀ y, 0 < f y) :
    ∀ᵐ y, variation (potential f) (landauMaster γ n f) y =
      ((∑ l, tangent l (flux γ l f) y) - 2 * f y * ∑ l, loss γ l (potential f) y) / n := by
  filter_upwards [Barrier.Entropy.Root.Uniqueness.separate n] with y hy
  have r (l : Label n) := separate l γ d p (fun a => norm_pos_iff.mp (hy l a))
  have w : landauMaster γ n f =
      (fun x => (∑ l, tangent l (weighted γ l f) x) / (n:ℝ)) := by
    rw [← master_eq γ (d.of_le (by decide))]
    funext z
    simp only [master,tangent_weighted _ γ d,sum_div]
  rw [w,variation_sum _ (fun a => (r a).1)]
  simp_rw [fun a => (r a).2]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,mul_assoc]

end JointFisher.Angular

end KacLandau
end
