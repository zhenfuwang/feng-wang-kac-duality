import KacLandau.ParabolicSpaceDensity

/-! # Exchangeable classical solutions between two spreading Gaussians -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau.Appendix
open Barrier Parabolic Parabolic.Interior

variable {n : ℕ} {P : PDF (Config n)} {γ ε M c A : ℝ} {χ : ℝ → ℝ}

/-- One choice of density has the strong L² evolution, classical equation
and both Gaussian bounds simultaneously. No spatial derivative of the
initial density is required to be bounded at infinity. -/
theorem enhanced_gaussian (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < ε)
    (cut : ViscousWalk.Profile χ) (rate : SmoothRate γ ε χ n) (dp : ContDiff ℝ ∞ P.val)
    (cp : 0 < c) (b : ∀ x, c * Equilibrium.law.tensor n x ≤ P x ∧
      P x ≤ A * Equilibrium.law.tensor n x) :
    ∃ (F : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      F 0 = P ∧ (∀ T > 0, IntegratedWeak (regularized γ ε χ n) T P F) ∧
      (∀ t ≥ 0, ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ F t x ∧
        F t x ≤ A * Heat.K (1 + 2*ε*t) x) ∧
      Strong (A * Heat.C n) F V ∧ Trace P V ∧ Powers (regularized γ ε χ n) V ∧
      Enhanced γ ε χ (fun t => (F t).val) ∧ (∀ t ≥ 0, ∀ x, 0 < F t x) ∧
      (Exchangeable P.prob → ∀ t, Exchangeable (F t).prob) := by
  have d := ViscousWalk.consistent_profile γ p cut n lo hi
  obtain ⟨a,G,e,l,y⟩ := ViscousWalk.gaussian_limits_profile p cut lo hi cp b
  have cap : ∀ x, P x ≤ A * Heat.C n := by rw [← e]; exact (l 0).cap
  obtain ⟨F,h,i,f,v⟩ := pdf_of_limit p rate (fun r => (cut.range r).1) dp cap d l
  obtain ⟨V,u⟩ := strong d.dense f
  have bd (t : ℝ) (ht : 0 ≤ t) : ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ F t x ∧
      F t x ≤ A * Heat.K (1 + 2*ε*t) x := by
    have a : ∀ x, c * Heat.K (1 + 2*ε*t) x ≤ G t x ∧ G t x ≤ A * Heat.K (1 + 2*ε*t) x := by
      simpa only [ViscousWalk.spread,ViscousWalk.width,max_eq_left ht] using y t ht
    have r := (h.smooth t ht).continuous
    have q := (Heat.K_smooth (n := n) (1+2*ε*t)).continuous
    exact fun x => ⟨le_of_ae (continuous_const.mul q) r
      ((v t).mono fun z hz => (a z).1.trans_eq hz.symm) x,
      le_of_ae r (continuous_const.mul q) ((v t).mono fun z hz => hz.trans_le (a z).2) x⟩
  exact ⟨F,V,i,fun _ q => (integrated_iff q (fun φ w k => (d φ w k).int')).mpr (d.weak f),
    bd,u,trace d.dense f u,u.powers (Interior.smooth_core rate) (fun _ => d.weak f),h,
    fun t ht x => (mul_pos cp (Heat.K_pos _ x)).trans_le (bd t ht x).1,
    fun hp t => (ViscousWalk.equivariant γ p cut n).limit hp (f t).dual⟩

end KacLandau.Appendix
end
