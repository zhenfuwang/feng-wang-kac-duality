import KacLandau.AppendixInitialMass
import KacLandau.AppendixInitialDensity
import KacLandau.TensorTime
import KacLandau.WeakTests

/-!
# Appendix A. Factorized initial data for the regularized master equation

The same sequence of smooth positive densities works at every particle
number. Its products have a uniform cap and converge in L¹, in particular
against the compact tests required in the passage to the limit.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.Appendix

theorem weak_of_lOne {n : ℕ} {Q : ℕ → PDF (Config n)} {P : PDF (Config n)}
    (h : Tendsto (fun m => lOne ((Q m).val - P.val)) atTop (𝓝 0)) :
    WeakTests Q atTop P := by
  intro φ d k
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous d.continuous
  have i (R : PDF (Config n)) : Integrable (fun x => R x * φ x) :=
    R.int.mul_bdd d.continuous.aestronglyMeasurable (ae_of_all _ b)
  have l (m) : dist (∫ x, φ x ∂(Q m).prob) (∫ x, φ x ∂P.prob) ≤
      lOne ((Q m).val - P.val) * C := by
    rw [Real.dist_eq,PDF.expect,PDF.expect,← integral_sub (i _) (i _),lOne,← integral_mul_const]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (((Q m).int.sub P.int).abs.mul_const C) ?_)
    refine ae_of_all _ fun x => ?_
    simp only [Pi.sub_apply,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (b x)) (abs_nonneg _)
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) l (by simpa only [zero_mul] using h.mul_const C)

structure InitialApproximation (P : PDF Velocity) (M : ℝ) (Q : ℕ → PDF Velocity) : Prop where
  smooth : ∀ m, ContDiff ℝ ∞ (Q m).val
  gaussian : ∀ m, GaussianBounds (Q m)
  cap : ∀ m x, Q m x ≤ initialCap M
  distance : ∀ m, lOne ((Q m).val - P.val) ≤ 4 * shrink m

variable {P : PDF Velocity} {M : ℝ} {Q : ℕ → PDF Velocity}

theorem InitialApproximation.tensor_smooth (h : InitialApproximation P M Q) (m n : ℕ) :
    ContDiff ℝ ∞ ((Q m).tensor n).val := by
  change ContDiff ℝ ∞ (fun x : Config n => ∏ i, Q m (x i))
  exact contDiff_prod (f := fun i (x : Config n) => Q m (x i)) fun i _ =>
    (h.smooth m).comp (show ContDiff ℝ ∞ (fun x : Config n => x i) by fun_prop)

theorem InitialApproximation.tensor_cap (h : InitialApproximation P M Q)
    (m n : ℕ) (x : Config n) : (Q m).tensor n x ≤ (initialCap M)^n := by
  rw [PDF.tensor_apply]
  simpa using prod_le_prod (s := univ) (f := fun i => Q m (x i)) (g := fun _ => initialCap M)
    (fun i _ => (Q m).nonneg _) (fun i _ => h.cap m _)

theorem InitialApproximation.tensor_gaussian (h : InitialApproximation P M Q) (m n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : Config n,
      c * Equilibrium.law.tensor n x ≤ (Q m).tensor n x ∧
      (Q m).tensor n x ≤ C * Equilibrium.law.tensor n x := by
  obtain ⟨c,C,p,b⟩ := h.gaussian m
  refine ⟨c^n,C^n,pow_pos p _,fun x => ?_⟩
  have a := prod_le_prod (s := univ)
    (f := fun i => c * Equilibrium.law (x i)) (g := fun i => Q m (x i))
    (fun i _ => mul_nonneg p.le (Equilibrium.law.nonneg _)) (fun i _ => (b (x i)).1)
  have u := prod_le_prod (s := univ)
    (f := fun i => Q m (x i)) (g := fun i => C * Equilibrium.law (x i))
    (fun _ _ => (Q m).nonneg _) (fun i _ => (b (x i)).2)
  simpa only [PDF.tensor_apply,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    And.intro a u

theorem InitialApproximation.tensor_lOne (h : InitialApproximation P M Q) (n : ℕ) :
    Tendsto (fun m => lOne (((Q m).tensor n).val - (P.tensor n).val)) atTop (𝓝 0) := by
  have a := squeeze_zero (fun m => lOne_nn _) h.distance
    (by simpa only [mul_zero] using shrink_lim.const_mul 4)
  have k := (((((a.div_const 2).const_sub 1).pow n).const_sub 1).const_mul 2)
  simp only [zero_div,sub_zero,one_pow,sub_self,mul_zero] at k
  exact squeeze_zero (fun _ => lOne_nn _) (fun m => (Q m).tensor_lOne P n) k

theorem InitialApproximation.tensor_weak (h : InitialApproximation P M Q) (n : ℕ) :
    WeakTests (fun m => (Q m).tensor n) atTop (P.tensor n) :=
  weak_of_lOne (h.tensor_lOne n)

theorem initial_regularization (P : PDF Velocity) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M) :
    ∃ Q : ℕ → PDF Velocity, InitialApproximation P M Q ∧
      ∀ n, WeakTests (fun j => (Q j).tensor n) atTop (P.tensor n) := by
  choose R d g c a using fun j => density_approx P m b (shrink_pos j) (shrink_le j)
  have h : InitialApproximation P M R := ⟨d,g,c,a⟩
  exact ⟨R,h,h.tensor_weak⟩

end KacLandau.Appendix
end
