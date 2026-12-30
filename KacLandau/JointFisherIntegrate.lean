import KacLandau.JointFisherVariation

/-! # Zero integral of angular derivatives with a singular collision diagonal -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

variable (l : Label n) {g : Config n → ℝ} {x : Config n}

open Barrier.Entropy

theorem product {u : Config n → ℝ} (d : DifferentiableAt ℝ f x)
    (a : ∀ s y, f (hit l s y) = f y) (c : DifferentiableAt ℝ u x) :
    tangent l (fun y => f y * u y) x = f x * tangent l u x := by
  have h : hit l 0 x = x := collide_zero _ _ _ _ _
  have b : DifferentiableAt ℝ f (hit l 0 x) := h.symm ▸ d
  have v := b.hasFDerivAt.comp_hasDerivAt 0 (hit_deriv l x 0)
  rw [show (f ∘ fun s => hit l s x) = fun _ => f x from funext (fun s => a s x),h] at v
  have j := v.unique (hasDerivAt_const 0 _)
  simp only [tangent,fderiv_fun_mul d c,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    j,mul_zero,add_zero]

theorem remove (d : ∀ x, rel l x ≠ 0 → ContDiffAt ℝ 1 f x)
    (i : Integrable (tangent l f)) : (∫ x, tangent l f x) = 0 := by
  by_cases e : l.1 = l.2.1
  · simp [tangent,firstV,e]
  have b (k) : (∫ x, Root.localize k l x * tangent l f x) = 0 := by
    let F (x) := Root.localize k l x * f x
    have c : ContDiff ℝ 1 F := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : rel l x = 0
      · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
        have h : ‖rel l x‖ < radius k := by simpa [hx] using radius_pos k
        filter_upwards [(rel_cont l).norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
        simp only [F,Root.small k l (le_of_lt hy),zero_mul]
      exact (Root.loc_smooth k l).contDiffAt.mul (d x hx)
    have t : HasCompactSupport F := (Root.loc_compact k l).mul_right
    have u : (∫ x, tangent l F x) = 0 := by
      simpa using angular_integral_zero l (continuous_const (y := (1:ℝ))) (fun _ _ => rfl) c t
    refine Eq.trans (integral_congr_ae ?_) u
    filter_upwards [Root.Uniqueness.separate n] with x hx
    symm
    refine product l ((Root.loc_smooth k l).differentiable (by decide) x)
      (Root.loc_hit k l) ((d x (norm_pos_iff.mp (hx l e))).differentiableAt (by decide))
  have j (k) : Integrable (fun x => Root.localize k l x * tangent l f x) :=
    i.bdd_mul (Root.loc_smooth k l).continuous.aestronglyMeasurable (c := 1) (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (Root.unit k l x).1).le.trans (Root.unit k l x).2)
  have r := tendsto_integral_of_dominated_convergence (fun x => ‖tangent l f x‖)
    (fun k => (j k).1) i.norm (fun k => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg (Root.unit k l x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Root.unit k l x).2)
    (show ∀ᵐ x, Tendsto (fun k => Root.localize k l x * tangent l f x) atTop (𝓝 (tangent l f x)) from
      (Root.Uniqueness.separate n).mono (fun x hx => by
        simpa using (Root.loc_lim l (hx l e).ne').mul_const (tangent l f x)))
  simp_rw [b] at r
  exact tendsto_nhds_unique r tendsto_const_nhds

end JointFisher.Angular

end KacLandau
end
