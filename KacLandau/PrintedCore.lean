import KacLandau.PrintedCoreBackground
import KacLandau.PrintedCorePhysical

/-! # Normalized physical inputs for the literal Appendix A regularization -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

theorem small_pow {f : ℝ → ℝ} (t : Tendsto f (𝓝[>] 0) (𝓝[>] 0))
    (n : ℕ) (h : n ≠ 0) : Tendsto (fun x => f x ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa [zero_pow h] using (t.mono_right nhdsWithin_le_nhds).pow n
  exact (t.eventually self_mem_nhdsWithin).mono fun _ p => pow_pos p n

theorem all_traces {C : ℝ} {η P : PDF Velocity} (k : Kernel η C) (d : Seed P) :
    ∃ c > 0, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ Q : PDF Velocity,
      let b := ρ^12
      let ε := b^6
      c ≤ ∫ x, prod (full b ε (main (conv P η) ε) (correction (conv Q η) ε)) x *
        inside cutoff (b^2) x := by
  have cpos : 0 < C := (by norm_num : (0:ℝ) < 2).trans_le k.large
  obtain ⟨L,_,v⟩ := inside_budget (M := 3 * (C+1)^2) (by positivity) cutoff_diff cutoff_supp
  obtain ⟨c,a,t⟩ := trace k d
  refine ⟨c/2,by positivity,?_⟩
  have b := small_pow tendsto_id 12 (by decide)
  have e := small_pow b 6 (by decide)
  have h := small_pow b 2 (by decide)
  have y : ∀ᶠ ε in 𝓝[>] (0:ℝ), c/2 ≤ (1-ε^8)^2*c - ε^4*L := by
    have r : Continuous (fun ε : ℝ => (1-ε^8)^2*c - ε^4*L) := by fun_prop
    exact (r.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (le_mem_nhds (by simpa using half_lt_self a))
  filter_upwards [h.eventually t,e.eventually y,e.eventually self_mem_nhdsWithin,
    h.eventually self_mem_nhdsWithin,(e.mono_right nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
    (h.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num))]
    with ρ m q r s u w
  intro Q
  exact q.trans ((sub_le_sub (mul_le_mul_of_nonneg_left m (sq_nonneg _)) le_rfl).trans
    (background_bound (conv_smooth k P).continuous (conv_smooth k Q).continuous
      (conv_cap k P) (conv_cap k Q) v _ ⟨s,w.le⟩ ⟨r,u.le⟩))

end KacLandau.Appendix.Printed.Core

namespace KacLandau.Appendix.Printed
open Core ContinuousLinearMap

/-- One fixed smooth radial mollifier works at every sufficiently small scale.
The physical input is an even smooth probability with normalized energy. The
convolution in the equality is exactly the one in the printed formula. -/
theorem exists_core :
    ∃ (η : PDF Velocity) (κ : ℝ → ℝ) (A c : ℝ),
      ContDiff ℝ ∞ η.val ∧ HasCompactSupport η.val ∧
      Function.support η.val ⊆ Metric.ball 0 1 ∧
      (∀ x y, ‖x‖ = ‖y‖ → η x = η y) ∧
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ r, κ r ∈ Icc 0 1) ∧
      1 ≤ A ∧ 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      let b := ρ^12
      let ε := b^6
      ∃ (p q : Velocity → ℝ) (P : PDF Velocity) (u : 0 < ε),
        ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧ NormalEnergy P ∧
        (∫ v : Velocity, v ∂P.prob) = 0 ∧ Packet ρ ε A p q ∧
        (∀ x, p x + q x = ε^3 * (P.val ⋆[mul ℝ ℝ] (HardScale.dilate u η).val) (ε • x)) ∧
        c ≤ ∫ x, prod (full b ε p q) x * Hard.quad κ (Hard.innerRamp (b^2)) x := by
  obtain ⟨η,A,k⟩ := kernel_exists
  obtain ⟨P,d⟩ := seed_exists k
  obtain ⟨c,a,t⟩ := all_traces k d
  refine ⟨η,cutoff,A,c,k.smooth,k.compact,?_,k.radial,cutoff_diff,cutoff_supp,
    cutoff_unit,(by norm_num : (1:ℝ) ≤ 2).trans k.large,a,?_⟩
  · intro v hv
    exact mem_ball_zero_iff.mpr ((k.small _ hv).trans (by norm_num))
  have e := small_pow (small_pow tendsto_id 12 (by decide)) 6 (by decide)
  filter_upwards [self_mem_nhdsWithin,t,e.eventually (physical k d),e.eventually self_mem_nhdsWithin,
    (e.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds zero_lt_one)]
    with ρ r q y p u
  obtain ⟨Q,R,h,i,n,m,z⟩ := y p
  exact ⟨_,_,R,p,h,i,n,m,packet k d Q r ⟨p,u.le⟩ (by norm_num [← pow_mul]),z,q Q⟩

end KacLandau.Appendix.Printed
end
