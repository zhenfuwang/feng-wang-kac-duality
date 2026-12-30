import KacLandau.HierarchyPositiveContact
import KacLandau.HierarchyTraceLocal

/-! # Propagation of strict positivity from an arbitrary positive time -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace KacLandau
variable {γ M T s r b C : ℝ} {f : Curve} {a : ScalarField} {z : Velocity}

namespace Expansion

theorem joint (h : Regular f a) (sp : 0 < s) (z : Velocity) :
    ContinuousAt (fun p : ℝ × Velocity => f p.1 p.2) (s,z) := by
  let j (p : ℝ × Velocity) : ℝ × Config 1 := (p.1,fun _ => p.2)
  have k : ContinuousAt (fun p : ℝ × Config 1 => (f p.1).tensor 1 p.2) (j (s,z)) :=
    Hierarchy.Trace.tensor_joint h sp _
  have d := k.comp
    (show ContinuousAt j (s,z) by unfold j; fun_prop)
  simpa [Function.comp_def,j,PDF.tensor_apply] using d

set_option maxHeartbeats 600000 in
theorem propagate (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (sp : 0 < s) (st : s < T) (rp : 0 < r) (cp : 0 < C) (bp : 0 ≤ b)
    (init : ∀ y, 0 ≤ cap r z y → C * cap r z y ^ 2 ≤ f s y)
    (x : Velocity) (xp : 0 < cap (radiusSq r b s T) z x) : 0 < f T x := by
  let R := √(radiusSq r b s T)
  let D : Set (ℝ × Velocity) :=
    {p | p.1 ∈ Icc s T ∧ 0 ≤ cap (radiusSq r b s p.1) z p.2}
  have ball {p : ℝ × Velocity} (hp : p ∈ D) : p.2 ∈ closedBall z R := by
    rw [mem_closedBall,dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    exact (sub_nonneg.mp hp.2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub hp.1.2 (le_refl s)) bp) r)
  have cl : IsClosed D := by
    have c : Continuous (fun p : ℝ × Velocity => cap (radiusSq r b s p.1) z p.2) := by
      unfold cap radiusSq; fun_prop
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_const c)
  have k : IsCompact D := (isCompact_Icc.prod (isCompact_closedBall z R)).of_isClosed_subset cl
    (fun _ hp => ⟨hp.1,ball hp⟩)
  obtain ⟨κ,B,kp,H⟩ := uniform h mom T z (show 0 ≤ R from Real.sqrt_nonneg _)
  obtain ⟨L,sl⟩ := strict kp rp b (max B 0)
  let G := fun p : ℝ × Velocity => subsolution C L s r b z p.1 p.2 - f p.1 p.2
  have reg := (h.reference mom).toRegular
  have cnt : ContinuousOn G D := by
    intro p hp
    exact ((show ContinuousAt (fun q : ℝ × Velocity =>
      subsolution C L s r b z q.1 q.2) p by unfold subsolution weight cap radiusSq; fun_prop).sub
        (joint reg (sp.trans_le hp.1.1) p.2)).continuousWithinAt
  have hx : (T,x) ∈ D := ⟨right_mem_Icc.mpr st.le,xp.le⟩
  obtain ⟨⟨t,y⟩,hy,m⟩ := k.exists_isMaxOn ⟨_,hx⟩ cnt
  have e : G (t,y) ≤ 0 := by
    by_contra! e
    have ht : t ∈ Icc s T := hy.1
    have q : 0 < cap (radiusSq r b s t) z y := by
      refine lt_of_le_of_ne hy.2 fun eq => ?_
      simp only [G,subsolution,← eq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero] at e
      exact (not_lt_of_ge ((f t).nonneg y)) (by linarith)
    have lt : s < t := by
      refine lt_of_le_of_ne ht.1 fun eq => ?_
      subst t
      simp [G,subsolution,radiusSq,weight] at e
      simp [radiusSq] at q
      exact (not_lt_of_ge (init y q.le)) (by linarith)
    have tp := sp.trans lt
    obtain ⟨ell,tr,ch⟩ := H t ⟨tp,ht.2⟩ y (ball (p := (t,y)) hy)
    refine no_contact (t := t) (s := s) (r := r) (L := L) (C := C) (b := b) (κ := κ) (B := max B 0) (z := z) (x := y) h reg tp lt cp bp (le_max_right B 0) ell
      (tr.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (ch.trans (le_max_left _ _)) sl q e ?_ ?_
    · have c : Continuous (cap (radiusSq r b s t) z) := by unfold cap; fun_prop
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds q)] with w hw
      exact m (show (t,w) ∈ D from ⟨ht,le_of_lt hw⟩)
    · have c : Continuous (fun u => cap (radiusSq r b s u) z y) := by
        unfold cap radiusSq; fun_prop
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt),
        mem_nhdsWithin_of_mem_nhds (c.continuousAt.eventually (lt_mem_nhds q))] with u ut su hu
      exact m (show (u,y) ∈ D from ⟨⟨le_of_lt su,(le_of_lt ut).trans ht.2⟩,le_of_lt hu⟩)
  exact lt_of_lt_of_le (mul_pos (mul_pos cp (Real.exp_pos _)) (sq_pos_of_pos xp))
    (sub_nonpos.mp ((m hx).trans e))

end Expansion
open Expansion

theorem SmoothSolution.strictly_positive (h : SmoothSolution γ M f a)
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (x : Velocity) : 0 < f T x := by
  let s := T/2
  have sp : 0 < s := half_pos tp
  have st : s < T := half_lt_self tp
  obtain ⟨z,hz⟩ := (f s).prob_pos.exists
  have c := ((h.reference mom).rap.space s sp).continuousAt (x := z)
  obtain ⟨ε,ep,u⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.eventually (lt_mem_nhds (half_lt_self hz)))
  let r := ε^2
  have rp : 0 < r := sq_pos_of_pos ep
  have bp := div_nonneg (kinetic_nn (x-z)) (sub_nonneg.mpr st.le)
  refine propagate (z := z) h mom sp st rp (div_pos (half_pos hz) (sq_pos_of_pos rp)) bp ?_ x ?_
  · intro y hy
    have j : y ∈ closedBall z ε := by
      rw [mem_closedBall,dist_eq_norm]
      exact le_of_sq_le_sq (sub_nonneg.mp hy) ep.le
    refine le_trans ?_ (le_of_lt (u j))
    have v := pow_le_pow_left₀ hy (show cap r z y ≤ r from sub_le_self _ (kinetic_nn _)) 2
    exact (mul_le_mul_of_nonneg_left v (div_pos (half_pos hz) (sq_pos_of_pos rp)).le).trans_eq
      (div_mul_cancel₀ _ (sq_pos_of_pos rp).ne')
  · simp only [cap,radiusSq,div_mul_cancel₀ _ (sub_pos.mpr st).ne',add_sub_cancel_right,rp]

end KacLandau
end
