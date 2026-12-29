import KacLandau.Forcing

/-! # Time derivative of the squared L² distance from a fixed rough datum -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

def sqDistance (P Q : PDF Velocity) := ∫ x, (P x - Q x)^2

theorem sqDistance_nn (P Q) : 0 ≤ sqDistance P Q := integral_nonneg fun _ => sq_nonneg _

@[simp] theorem sqDistance_self (P) : sqDistance P P = 0 := by simp [sqDistance]

variable {M t : ℝ} {P Q : PDF Velocity}

theorem sqDistance_est (m : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) :
    Integrable (fun x => (P x - Q x)^2) ∧ sqDistance P Q ≤ M * lOne (P.val - Q.val) := by
  have h : ∀ᵐ v, (P v - Q v)^2 ≤ M * |P v - Q v| := by
    filter_upwards [m,q] with v a b
    have e : |P v - Q v| ≤ M :=
      abs_le.mpr ⟨by linarith [P.nonneg v],by linarith [Q.nonneg v]⟩
    simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right e (abs_nonneg (P v - Q v))
  have k := (P.int.sub' Q.int).abs.const_mul M
  have i := k.mono_nonneg (((P.meas.sub Q.meas).pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun _ => sq_nonneg _) h
  refine ⟨i,?_⟩
  rw [lOne,← integral_const_mul]
  exact integral_mono_ae i k h

namespace Regular
variable {f : Curve} {a : ScalarField} (h : Regular f a)
  (m : ∀ s, 0 ≤ s → ∀ᵐ x, f s x ≤ M)
include h m

theorem sqDistance_zero :
    ContinuousWithinAt (fun s => sqDistance (f s) (f 0)) (Ici 0) 0 := by
  have k := (h.cont 0 (mem_Ici.mpr le_rfl)).const_mul M
  rw [mul_zero] at k
  change Tendsto _ _ (𝓝 (sqDistance (f 0) (f 0)))
  rw [sqDistance_self]
  refine squeeze_zero' (Eventually.of_forall fun _ => sqDistance_nn _ _) ?_ k
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (sqDistance_est (m s hs) (m 0 le_rfl)).2

theorem sqDistance_deriv (p : 0 < t) :
    HasDerivAt (fun s => sqDistance (f s) (f 0)) (2 * ∫ v, (f t v - f 0 v) * a t v) t := by
  obtain ⟨A,_,k⟩ := h.rap.bound 0 (t/2) (by linarith) (t+1)
  obtain ⟨B,_,l⟩ := h.dt.dom p
  let u : ScalarField := fun s x => (f s x - f 0 x)^2
  let v : ScalarField := fun s x => 2 * ((f s x - f 0 x) * a s x)
  have d (s x) (hs : 0 < s) : HasDerivAt (fun r => u r x) (v s x) s := by
    simpa only [u,v,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,mul_assoc] using
      ((h.deriv s hs x).sub_const (f 0 x)).fun_pow 2
  have b : ∀ᵐ x, ∀ s ∈ Icc (t/2) (t+1), ‖v s x‖ ≤ 2*(A+M)*(B * decay x) := by
    filter_upwards [m 0 le_rfl] with x hx
    intro s hs
    have w : ‖f s x - f 0 x‖ ≤ A + M :=
      (norm_sub_le _ _).trans (add_le_add (by simpa using k s hs x)
        (by rw [Real.norm_of_nonneg ((f 0).nonneg _)]; exact hx))
    rw [show v s x = _ from rfl (a := 2 * ((f s x - f 0 x) * a s x)),← mul_assoc,
      norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have g := mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)
    exact mul_le_mul g (l s hs x) (norm_nonneg _) ((by positivity : 0 ≤ 2 * ‖f s x - f 0 x‖).trans g)
  rw [← integral_const_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := v)
    (Icc_mem_nhds (by linarith : t/2 < t) (by linarith : t < t+1))
    (Eventually.of_forall fun s => (((f s).meas.sub (f 0).meas).pow_const 2).aestronglyMeasurable)
    (sqDistance_est (m t p.le) (m 0 le_rfl)).1
    ((measurable_const.mul (((f t).meas.sub (f 0).meas).mul
      (h.dt.space _ p).measurable)).aestronglyMeasurable) b
    ((decay_int.const_mul B).const_mul _) (ae_of_all _ fun x s hs => d s x (by linarith [hs.1]))).2

end Regular
end KacLandau
end
