import KacLandau.PrintedJumpTime
import KacLandau.PrintedJumpField
import KacLandau.PrintedJumpBounds

/-! # Quantitative gain on a compact part of the scaled configuration space

The layer of thickness b² crosses the step of height b. The inner derivative
retains a positive pairing over a scaled time of order 1/b. The integrated
outer derivative cannot do so, and the discrepancy yields a Fisher test
with payoff of order 1/b². No normalization of the density is needed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard

private theorem payoff_estimate {h c K : ℝ} (p : 0 < h) (q : 0 < c)
    (l : 0 < K) (w : h < c/(4*K)) :
    ∃ a > 0, (c^2/(8*K))/h ≤ 2*a*(c/2) - (a+a^2)*K*h := by
  let a := c/(4*K*h)
  have u : 0 < a := by unfold a; positivity
  refine ⟨a,u,?_⟩
  have t : K*h < c/4 := by
    linarith only [(lt_div_iff₀ (by positivity : 0 < 4*K)).mp w]
  have e : a*K*h = c/4 := by unfold a; field_simp
  have r : c^2/(8*K)/h = a*(c/2) := by unfold a; field_simp; norm_num
  rw [r]
  nlinarith only [mul_le_mul_of_nonneg_left t.le u.le,congrArg (fun z => a*z) e]

theorem gain {κ : ℝ → ℝ} (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    {M c : ℝ} (p : 0 < M) (q : 0 < c) :
    ∃ A C R : ℝ, 0 < A ∧ 0 < C ∧ 0 < R ∧
      ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ G, Evolution b (C/b) G →
        (∀ t ∈ Icc 0 (C/b), ∀ x, G t x ≤ M) →
        c ≤ (∫ x, G 0 x * quad κ (innerRamp (b^2)) x) →
        ∃ t ∈ Ioc 0 (C/b), ∃ v : JointFisher.Field 2,
          (∀ x, R < energy x → v.val x = 0) ∧
          A/b^2 ≤ ∫ x, G t x * JointFisher.integrand v x := by
  obtain ⟨K,R,l,r,e⟩ := rem_cost d k p
  obtain ⟨C,t,w⟩ := separate_ramps d k p q
  have y (z : ℝ) (u : 0 < z) : ∀ᶠ b in 𝓝[>] (0:ℝ), b^2 < z :=
    (show Continuous (fun b : ℝ => b^2) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using u))
  refine ⟨c^2/(8*K),C,R,by positivity,t,r,?_⟩
  filter_upwards [self_mem_nhdsWithin,y (1/8) (by positivity),y (c/(4*K)) (by positivity),w]
    with b (pb : 0 < b) h s f
  intro G E H i
  obtain ⟨τ,hτ,gap⟩ := f G E H i
  have n := Ioc_subset_Icc_self hτ
  have g := E.cont τ n
  obtain ⟨a,u,best⟩ := payoff_estimate (pow_pos pb 2) q l s
  obtain ⟨support,rr⟩ := e _ ⟨pow_pos pb 2,h.le⟩ a u.le
  obtain ⟨j,err⟩ := rr _ g (fun x => ⟨E.nn _ n x,H _ n x⟩)
  refine ⟨τ,hτ,localField (b^2) (dilation d k a),support,?_⟩
  have i₁ : Integrable (fun x => G τ x * inside κ (b^2) x) :=
    (g.mul (quad_smooth d (inner_smooth _)).continuous).integrable_of_hasCompactSupport
      (quad_compact k _).mul_left
  have i₂ : Integrable (fun x => G τ x * outside κ (b^2) x) :=
    (g.mul (quad_smooth d (outer_smooth _)).continuous).integrable_of_hasCompactSupport
      (quad_compact k _).mul_left
  have z (x) : G τ x * JointFisher.integrand (localField (b^2) (dilation d k a)) x =
      2*a * (G τ x * inside κ (b^2) x - G τ x * outside κ (b^2) x) +
        G τ x * remainder (b^2) (dilation d k a) x := by
    rw [strip_identity]
    unfold inside outside
    ring
  simp_rw [z]
  rw [integral_add ((i₁.sub' i₂).const_mul _) j,integral_const_mul,integral_sub i₁ i₂]
  exact best.trans (by linarith only [(abs_le.mp err).1,
    mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ 2*a)])

end KacLandau.Appendix.Printed
end
