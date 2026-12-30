import KacLandau.HardPairings
import KacLandau.HardStripLimit
import KacLandau.HardAngular
import KacLandau.HardScaleSolution
import KacLandau.HardInitial
import KacLandau.HardBalanced

/-! # Prescribed amplification for all sufficiently small positive viscosities -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Hard

open Appendix Barrier HardScale Parabolic.Interior

/-- For any prescribed factor, the same two test functions work for all
sufficiently small positive viscosities. The datum is allowed to vary. -/
theorem scaled_growth {D : ℝ} (p : 0 < D) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ (Q : PDF Velocity) (F : ℝ → PDF (Config 2)),
      ContDiff ℝ ∞ Q.val ∧ GaussianBounds Q ∧ NormalEnergy Q ∧
      (∫ v : Velocity, v ∂Q.prob) = 0 ∧ (∀ γ, FiniteFisher γ Q) ∧
      Enhanced (-3) ε cutoffProfile (fun t => (F t).val) ∧ F 0 = Q.tensor 2 ∧
      (∀ T > 0, IntegratedWeak (regularized (-3) ε cutoffProfile 2) T (Q.tensor 2) F) ∧
      ∃ t ∈ Ioo 0 ε, ENNReal.ofReal D * (F 0).jointFisher < (F t).jointFisher := by
  obtain ⟨P,κ,c,d,k,sym,_,f,a,b,_,q,l⟩ := exists_initial
  obtain ⟨C,M,m,u,v⟩ := balanced_data d k sym (f 0)
  obtain ⟨h,hp,h₁,h₂⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
    (l.and (strip_jump a b q (mul_pos p m) M))).exists
  obtain ⟨ψ,j,w,z⟩ := L0_outside a (outer_smooth h) b (half_pos hp) (outer_vanish hp)
  have y := quad_smooth a (inner_smooth h)
  have r := quad_compact b (innerRamp h)
  obtain ⟨T,tpos,L⟩ := separate q (y.of_le (by simp)) r
    (L0_inside a (inner_smooth h) (inner_vanish hp)) (j.of_le (by simp)) w z
    (quad_smooth a (outer_smooth h)).continuous (quad_compact b _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    heat_small T zero_lt_one,L,v] with ε (e : 0 < ε) (o : ε < 1) et test choose
  obtain ⟨Q,g,G,N,Z,H,B,I,U⟩ := choose e o.le y.continuous r (by positivity : 0 < c/4)
  obtain ⟨F,E,i,X,Y,W⟩ := exists_scaled e (tensor_smooth g 2) u B
  obtain ⟨t,ht,gap⟩ := test (W T tpos) (by linarith only [h₁,(abs_lt.mp U).1])
  have amp := h₂ _ (Y t) gap
  rw [dilate_tensor] at i X
  refine ⟨dilate e Q,F,dilate_smooth e g,G,N,Z,H,E,i,X,ε^3*t,
    ⟨mul_pos (pow_pos e _) ht.1,?_⟩,?_⟩
  · calc
      ε^3*t ≤ ε^3*T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = ε*(ε^2*T) := by ring
      _ < ε := mul_lt_of_lt_one_right e et
  have left : ENNReal.ofReal (ε^2) * (F 0).jointFisher = (Q.tensor 2).jointFisher := by
    have s₀ := rescale_fisher e F 0
    rw [mul_zero] at s₀
    rw [← s₀,rescale,mul_zero,i,← dilate_tensor,dilate_inv]
  rw [rescale_fisher,ENNReal.ofReal_mul p.le] at amp
  by_contra! bad
  have z₀ := mul_le_mul_right bad (ENNReal.ofReal (ε^2))
  rw [mul_left_comm,left] at z₀
  exact (not_lt_of_ge (z₀.trans (mul_le_mul_right I (ENNReal.ofReal D)))) amp

end KacLandau.Hard
end
