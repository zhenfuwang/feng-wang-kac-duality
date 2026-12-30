import KacLandau.HardScaleDensity
import KacLandau.HardScaleGenerator
import KacLandau.ParabolicSpaceSolvability

/-! # Rescaling the classical positive-viscosity solutions of Appendix A

Length ε and time ε³ reduce the Coulomb hard cutoff to the fixed unit
cutoff. The viscosity in these variables is ε². All time changes are
made directly in the integrated equation, without a regularity assumption
on derivatives of the law at the initial time.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.HardScale
open Barrier Appendix Parabolic.Interior

variable {n : ℕ} {P : PDF (Config n)} {F : ℝ → PDF (Config n)} {ε T M : ℝ}

private theorem time_change {g : ℝ → ℝ} {c : ℝ} (a : 0 < c) (b : 0 < T)
    (h : IntegrableOn g (Icc 0 (c * T))) :
    IntegrableOn (fun s => c * g (c * s)) (Icc 0 T) ∧
    ∀ t ≥ 0, (∫ s in Ioc 0 t, c * g (c * s)) = ∫ s in Ioc 0 (c * t), g s := by
  have i := ((intervalIntegrable_iff_integrableOn_Icc_of_le
    (mul_pos a b).le).mpr h).comp_mul_left (c := c)
  rw [zero_div,mul_div_cancel_left₀ _ a.ne'] at i
  refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le b.le).mp i).const_mul c,?_⟩
  intro t ht
  rw [integral_const_mul,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_mul_left g a.ne', mul_zero,
    intervalIntegral.integral_of_le (mul_nonneg a.le ht),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ a.ne',one_mul]

def rescale (p : 0 < ε) (F : ℝ → PDF (Config n)) (t : ℝ) :=
  dilate (inv_pos.mpr p) (F (ε^3 * t))

theorem rescale_fisher (p : 0 < ε) (F : ℝ → PDF (Config n)) (t : ℝ) :
    (rescale p F t).jointFisher = ENNReal.ofReal (ε^2) * (F (ε^3 * t)).jointFisher := by
  rw [rescale,dilate_fisher,inv_inv]

theorem rescale_weak (p : 0 < ε) (tpos : 0 < T) (i : F 0 = dilate p P)
    (b : ∀ t x, rescale p F t x ≤ M)
    (w : IntegratedWeak (regularized (-3) ε cutoffProfile n) (ε^3 * T) (dilate p P) F) :
    IntegratedWeak (gen ε n) T P (rescale p F) := by
  refine ⟨?_,⟨M,ae_of_all _ fun s => ae_of_all _ (b s)⟩,?_⟩
  · rw [rescale,mul_zero,i,dilate_inv]
  intro φ d k
  let ψ := fun x => φ (ε⁻¹ • x)
  have a : ContDiff ℝ 2 ψ := d.comp (contDiff_id.const_smul ε⁻¹)
  have u : HasCompactSupport ψ :=
    k.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero p.ne')))
  let g (s : ℝ) := ∫ x, regularized (-3) ε cutoffProfile n ψ x ∂(F s).prob
  have e (s : ℝ) : (∫ x, gen ε n φ x ∂(rescale p F s).prob) = ε^3 * g (ε^3 * s) := by
    rw [rescale,dilate_expect]
    simp_rw [← regularized_scale p d]
    exact integral_const_mul _ _
  obtain ⟨i',eq⟩ := w.equation ψ a u
  have c := pow_pos p 3
  obtain ⟨j,z⟩ := time_change (g := g) c tpos i'
  simp_rw [e]
  refine ⟨j,fun t ht => ?_⟩
  have r := eq (ε^3 * t) ⟨mul_nonneg c.le ht.1,mul_le_mul_of_nonneg_left ht.2 c.le⟩
  rw [dilate_expect] at r
  simp only [ψ,inv_smul_smul₀ p.ne'] at r
  rw [rescale,dilate_expect,z t ht.1]
  exact r

/-- Classical solutions of the original hard-cutoff equation and the
uniform cap and exact weak equation in the rescaled variables. -/
theorem exists_scaled (p : 0 < ε) (d : ContDiff ℝ ∞ P.val) (m : 0 < M)
    (b : ∀ x, P x ≤ M) :
    ∃ F : ℝ → PDF (Config n),
      Enhanced (-3) ε cutoffProfile (fun t => (F t).val) ∧ F 0 = dilate p P ∧
      (∀ T > 0, IntegratedWeak (regularized (-3) ε cutoffProfile n) T (dilate p P) F) ∧
      (∀ t x, rescale p F t x ≤ M) ∧ ∀ T > 0, IntegratedWeak (gen ε n) T P (rescale p F) := by
  obtain ⟨F,h,i,u,w,_⟩ := classical_bounded (γ := -3) le_rfl (by norm_num) p
    (profile_truncation : ViscousWalk.Profile cutoffProfile)
    (smooth_rate (-3) p profile_smooth profile_zero) (dilate_smooth p d)
    (mul_pos (inv_pos.mpr (pow_pos p _)) m) (dilate_cap p b)
  have v (t x) : rescale p F t x ≤ M := by
    have r := dilate_cap (inv_pos.mpr p) (u (ε^3 * t)) x
    rw [inv_pow,inv_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ p.ne'),one_mul] at r
    exact r
  exact ⟨F,h,i,w,v,fun _ a => rescale_weak p a i v (w _ (mul_pos (pow_pos p _) a))⟩

end KacLandau.HardScale
end
