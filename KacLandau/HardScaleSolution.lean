import KacLandau.HardScale
import KacLandau.HardScaleGaussian

/-! # Physical-space bounds for the rescaled counterexample -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ContDiff ENNReal
namespace KacLandau.HardScale
open Barrier Appendix Parabolic.Interior

variable {n : ℕ} {Q : PDF Velocity} {F : ℝ → PDF (Config n)} {ε : ℝ}

theorem gaussian_high (g : GaussianBounds Q) (γ : ℝ) : HighMoment γ Q := by
  obtain ⟨_,A,_,b⟩ := g
  obtain ⟨m,r,i⟩ := Equilibrium.high γ
  refine ⟨m,r,Q.expect_int.mpr (((Equilibrium.law.expect_int.mp i).const_mul A).mono'
    (Q.meas.mul (br_cont m).measurable).aestronglyMeasurable ?_)⟩
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Q.nonneg _) (br_pos _ _).le),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b x).2 (br_pos _ _).le

theorem gaussian_tensor (g : GaussianBounds Q) (n : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ ∀ x, c * Equilibrium.law.tensor n x ≤ Q.tensor n x ∧
      Q.tensor n x ≤ A * Equilibrium.law.tensor n x := by
  obtain ⟨c,A,p,b⟩ := g
  refine ⟨c^n,A^n,pow_pos p n,fun x => ?_⟩
  have a := prod_le_prod (s := univ)
    (f := fun i => c * Equilibrium.law (x i)) (g := fun i => Q (x i))
    (fun i _ => mul_nonneg p.le (Equilibrium.law.nonneg _)) (fun i _ => (b (x i)).1)
  have u := prod_le_prod (s := univ)
    (f := fun i => Q (x i)) (g := fun i => A * Equilibrium.law (x i))
    (fun _ _ => Q.nonneg _) (fun i _ => (b (x i)).2)
  simpa only [PDF.tensor_apply,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    And.intro a u

/-- Uniqueness transfers the estimates between spreading Maxwellians to
the very same solution used in the rescaled weak equation. -/
theorem physical_bounds (p : 0 < ε) (d : ContDiff ℝ ∞ Q.val) (g : GaussianBounds Q)
    (h : Enhanced (-3) ε cutoffProfile (fun t => (F t).val)) (i : F 0 = Q.tensor n) :
    (∀ t ≥ 0, Exchangeable (F t).prob) ∧ (∀ t ≥ 0, ∀ x, 0 < F t x) ∧
    ∃ c A : ℝ, 0 < c ∧ ∀ t ≥ 0, ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ F t x ∧
      F t x ≤ A * Heat.K (1 + 2*ε*t) x := by
  obtain ⟨c,A,a,b⟩ := gaussian_tensor g n
  obtain ⟨G,_,j,_,l,_,_,_,v,z,y⟩ := enhanced_gaussian (γ := -3) le_rfl (by norm_num) p
    (profile_truncation : ViscousWalk.Profile cutoffProfile)
    (smooth_rate (-3) p profile_smooth profile_zero) (tensor_smooth d n) a b
  have eq (t) (u : 0 ≤ t) : (F t).val = (G t).val :=
    (h.classical t).unique (v.classical t) p.le (fun r => ((profile_truncation : ViscousWalk.Profile cutoffProfile).range r).1)
      (congrArg PDF.val (i.trans j.symm)) (right_mem_Icc.mpr u)
  have e : Exchangeable (Q.tensor n).prob := by
    rw [PDF.prob_tensor]
    exact fun σ => mp_block Q.prob σ.injective
  refine ⟨fun t u => ?_,fun t u => ?_,c,A,a,fun t u => ?_⟩
  · unfold PDF.prob
    rw [eq t u]
    exact y e t
  · rw [eq t u]
    exact z t u
  rw [eq t u]
  exact l t u

end KacLandau.HardScale
end
