import KacLandau.MomentODE
import KacLandau.Transport

/-! # Continuity of the energy-weighted tests up to the initial time -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

variable {P Q : PDF Velocity} {W : Velocity → ℝ} {C : ℝ}

theorem energy_change (p : NormalEnergy P) (q : NormalEnergy Q)
    (m : Measurable W) (b : ∀ x, |W x| ≤ C * size x) :
    |(∫ v, W v ∂P.prob) - (∫ v, W v ∂Q.prob)| ≤
      2 * C * ∫ x, (Q x - min (P x) (Q x)) * size x := by
  have k := P.expect_int.mp p.size_int
  have l := Q.expect_int.mp q.size_int
  have e : ∫ x, C * (P x * size x - Q x * size x) = 0 := by
    rw [integral_const_mul,integral_sub k l,← P.expect,← Q.expect,p.size_eq,q.size_eq,
      sub_self,mul_zero]
  have i : Integrable (fun x => (Q x - min (P x) (Q x)) * size x) := by
    have u := P.meas.min Q.meas
    refine l.mono' ((Q.meas.sub u).mul size_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (size_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ (le_min (P.nonneg _) (Q.nonneg _))) (size_pos _).le
  rw [P.expect,Q.expect,← integral_sub (P.expect_int.mp (p.cap_int m b))
    (Q.expect_int.mp (q.cap_int m b)),← integral_const_mul,← add_zero (∫ x, 2 * C *
      ((Q x - min (P x) (Q x)) * size x)),← e,← integral_add (i.const_mul (2*C))
        ((k.sub' l).const_mul C)]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ((i.const_mul _).add ((k.sub' l).const_mul _))
    (ae_of_all _ fun x => ?_))
  dsimp only
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)).trans_eq ?_
  rcases le_total (P x) (Q x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
  ring

theorem energy_test_cont {f : Curve} {I : Set ℝ}
    (d : L1ContinuousOn (fun t => (f t).val) I) (e : ∀ t ∈ I, NormalEnergy (f t))
    (m : Measurable W) (b : ∀ x, |W x| ≤ C * size x) :
    ContinuousOn (fun t => ∫ x, W x ∂(f t).prob) I := by
  intro t ht
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have k := (PDF.rem_energy_lim (fun n => f (s n)) (f t)
    (fun x => (size_pos x).le) (e t ht).size_int ((d t ht).comp hs)).const_mul (2*C)
  rw [mul_zero] at k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with n hn
  rw [Real.norm_eq_abs]
  exact energy_change (e _ hn) (e t ht) m b

theorem exp_bound {g : ℝ → ℝ} {T A : ℝ} (t : 0 ≤ T)
    (c : ContinuousOn g (Icc 0 T)) (d : ∀ x ∈ Ioo 0 T, DifferentiableAt ℝ g x)
    (b : ∀ x ∈ Ioo 0 T, deriv g x ≤ A * g x) :
    g T ≤ Real.exp (A*T) * g 0 := by
  let u := fun x => Real.exp (-A*x) * g x
  have h (x) (hx : x ∈ interior (Icc 0 T)) :
      HasDerivAt u (Real.exp (-A*x) * (-A*1) * g x + Real.exp (-A*x) * deriv g x) x := by
    rw [interior_Icc] at hx
    exact (((hasDerivAt_id' x).const_mul (-A)).exp).mul (d x hx).hasDerivAt
  have a : AntitoneOn u (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (ContinuousOn.mul (by fun_prop) c)
      (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(h x hx).deriv]
    rw [interior_Icc] at hx
    linarith only [mul_le_mul_of_nonneg_left (b x hx) (Real.exp_pos (-A*x)).le]
  have k := a (left_mem_Icc.mpr t) (right_mem_Icc.mpr t) t
  simp only [u,mul_zero,Real.exp_zero,inv_one,one_mul,neg_mul,Real.exp_neg] at k
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp k

theorem Reference.cut_bound {f : Curve} {a : ScalarField} {γ t M : ℝ}
    (h : Reference γ f a) (q : MomentCut) (ht : 0 ≤ t)
    (b : ∀ s, 0 ≤ s → ∀ᵐ x, f s x ≤ M) :
    (∫ v, q.W v ∂(f t).prob) ≤ Real.exp (momentRate M * t) * ∫ v, q.W v ∂(f 0).prob :=
  exp_bound ht ((energy_test_cont h.cont (fun s hs => h.normal s hs) q.growth_W.cont.measurable
    (C := (q.d⁻¹)^q.q) (fun x => (abs_of_pos (q.W_pos x)).le.trans (q.W_cap x))).mono
      Icc_subset_Ici_self) (fun _ hs => (h.weight_deriv q.valid hs.1).differentiableAt)
      (fun s hs => h.moment_rate q hs.1 (b s hs.1.le))

end KacLandau
end
