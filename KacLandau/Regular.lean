import KacLandau.TimeDecay
import KacLandau.Centering

/-! # Positive-time regularity of the reference solution -/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ContDiff
namespace KacLandau

abbrev Curve := ℝ → PDF Velocity
abbrev ScalarField := ℝ → Velocity → ℝ

/-- The seminorms of a C¹ Schwartz-valued solution used below, together with its
L¹ trace and uniform density bound. No bounds on derivatives at zero. -/
structure Regular (f : Curve) (a : ScalarField) : Prop where
  cont : L1ContinuousOn (fun t => (f t).val) (Ici 0)
  cap : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, 0 ≤ t → ∀ᵐ x, f t x ≤ M
  smooth : ∀ t, 0 < t → ContDiff ℝ ∞ (f t).val
  smoothDot : ∀ t, 0 < t → ContDiff ℝ ∞ (a t)
  rap : TimeRapid (fun s => (f s).val)
  rap₁ : TimeRapid (fun s => fderiv ℝ (f s).val)
  rap₂ : TimeRapid (fun s => fderiv ℝ (fderiv ℝ (f s).val))
  rap₃ : ∀ i j, TimeRapid (fun s => fderiv ℝ (fun v => hess (f s).val v i j))
  dt : TimeRapid a
  dt₁ : TimeRapid (fun s => fderiv ℝ (a s))
  deriv : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => f s x) (a t x) t
  mixed : ∀ t, 0 < t → ∀ x i,
    HasDerivAt (fun s => grad (f s).val x i) (grad (a t) x i) t

variable {f : Curve} {a : ScalarField} {γ T t : ℝ}

namespace Regular

theorem profile (h : Regular f a) (p : 0 < t) : Profile (f t).val :=
  ⟨(h.smooth t p).of_le (by norm_cast),h.rap.at_time p,h.rap₁.at_time p,h.rap₂.at_time p⟩

theorem zero_mass (h : Regular f a) (p : 0 < t) : (∫ v, a t v) = 0 := by
  have d := h.rap.integral_deriv h.dt h.deriv p
  simp only [PDF.mass] at d
  exact d.unique (hasDerivAt_const _ _)

theorem supp (h : Regular f a) (p : 0 < t) (v : Velocity) :
    f t v * score (f t) (a t) v = a t v := by
  unfold score
  by_cases e : f t v = 0
  · have m : IsLocalMin (fun r => f r v) t :=
      .of_forall fun r => e.le.trans ((f r).nonneg v)
    rw [e,zero_mul,m.hasDerivAt_eq_zero (h.deriv _ p _)]
  field_simp

theorem tensor (h : Regular f a) (p : 0 < t) (n : ℕ) :
    Integrable (tensorDot n (f t).val (a t)) ∧
      L1DerivAt (tensorCurve n f) (tensorDot n (f t).val (a t)) t := by
  obtain ⟨A,ha,u⟩ := h.rap.dom p
  obtain ⟨B,hb,v⟩ := h.dt.dom p
  refine tensor_deriv (Icc_mem_nhds (by linarith : t/2 < t) (by linarith : t < t+1))
    (convex_Icc _ _) (fun s hs => h.deriv s (by linarith [hs.1])) (h.dt.space _ p).measurable
    (decay_int.const_mul (A+B)) ?_ ?_ n
  · intro s hs x
    rw [← Real.norm_eq_abs]
    exact (u s hs x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (decay_pos x).le)
  · intro s hs x
    rw [← Real.norm_eq_abs]
    exact (v s hs x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (decay_pos x).le)

theorem flow (h : Regular f a) (l : -3 ≤ γ) (r : γ ≤ 1) (n : ℕ) :
    ProductFlow (collisions γ n) T f (fun t => tensorDot n (f t).val (a t))
      (fun t => landauMaster γ n ((f t).tensor n).val) := by
  refine ⟨tensor_cont ?_ n,fun t ht => (h.profile ht.1).tensor_valid l r n,
    fun t ht => (h.tensor ht.1 n).1,fun t ht => (h.tensor ht.1 n).2⟩
  intro s hs
  exact (h.cont s hs.1).mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)

end Regular

theorem Profile.grad {g : Velocity → ℝ} (h : Profile g) (i : Axis) :
    Rapid (fun v => KacLandau.grad g v i) := h.rap₁.apply _

theorem Profile.hess {g : Velocity → ℝ} (h : Profile g) (i j : Axis) :
    Rapid (fun v => KacLandau.hess g v i j) := (h.rap₂.apply _).apply _

theorem Profile.meas {P : PDF Velocity} (h : Profile P.val) (γ : ℝ) :
    Measurable (ratio γ P) := by
  have g i := (h.grad i).cont.measurable
  have k i j := (h.hess i j).cont.measurable
  unfold ratio raw pairOp pairGrad pairHess contract dot
  fun_prop

end KacLandau
end
