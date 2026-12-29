import KacLandau.SquareRate

/-! # Initial time control in L² -/

noncomputable section
open MeasureTheory Set
namespace KacLandau

structure Horizon (γ T M N : ℝ) (f : Curve) (a : ScalarField) : Prop where
  ref : Reference γ f a
  one : 1 ≤ M
  cap : ∀ t, 0 ≤ t → ∀ᵐ v, f t v ≤ M
  mom : MomentBound γ T f N

variable {γ T M N t : ℝ} {f : Curve} {a : ScalarField} {p : Velocity → Vec}

theorem Reference.horizon (d : Reference γ f a) (m : HighMoment γ (f 0)) (T : ℝ) :
    ∃ M N, Horizon γ T M N f a := by
  obtain ⟨M,y,h⟩ := d.cap
  obtain ⟨N,n⟩ := d.moments m.int T
  exact ⟨M,N,d,y,h,n⟩

namespace Horizon
variable (h : Horizon γ T M N f a)
include h

theorem slice (u : t ∈ Icc 0 T) : Slice γ M N (f t) :=
  ⟨h.ref.lower,h.ref.upper,h.one,h.mom.one,h.cap _ u.1,h.mom.int _ u,h.mom.bound _ u⟩

theorem distance (k : InitialScore γ (f 0) p) (u : t ∈ Ioc 0 T) :
    sqDistance (f t) (f 0) ≤
      (2 * distanceRate γ M N * (information γ (f 0) p + N)) * t := by
  have d := h.ref.toRegular
  have y : ContinuousOn (fun s => sqDistance (f s) (f 0)) (Icc 0 t) := by
    intro s hs
    rcases hs.1.eq_or_lt with r|r
    · subst s
      exact (d.sqDistance_zero h.cap).mono Icc_subset_Ici_self
    exact (d.sqDistance_deriv h.cap r).continuousAt.continuousWithinAt
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ (fun s =>
    2 * ∫ v, (f s v - f 0 v) * a s v) u.1 y (fun _ r => d.sqDistance_deriv h.cap r.1)
  rw [sqDistance_self,sub_zero,sub_zero] at e
  have q := (h.slice (t := s) ⟨hs.1.le,hs.2.le.trans u.2⟩).distance_le (d.profile hs.1)
    (h.ref.normal _ hs.1.le) k (h.cap 0 le_rfl) (d.dt.at_time hs.1) (h.ref.equation s hs.1)
  rw [← div_le_iff₀ u.1,← e]
  linarith only [q]

theorem gap (k : InitialScore γ (f 0) p) (w : Window γ) (b : Offset) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ∈ Ioc 0 T,
      information γ (f 0) p ≤ (∫ v, w.I b (f s) v) →
      ((∫ v, w.I b (f s) v) - information γ (f 0) p)^2 ≤
        A * s * ∫ v, w.total b (f s) v := by
  let D := 2 * distanceRate γ M N * (information γ (f 0) p + N)
  have d : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (distanceRate_nn h.one))
    (add_nonneg (information_nn _ _ _) (zero_le_one.trans h.mom.one))
  have y := w.pos
  have z := b.pos
  refine ⟨9216 * (w.δ⁻¹ * b.ε⁻¹) * (D+1),by positivity, fun s hs r => ?_⟩
  have l : (∫ v, (f s v - f 0 v)^2) ≤ (D+1)*s :=
    (h.distance k hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.1.le)
  have j := w.gap_sq b (h.ref.profile hs.1) k (sqDistance_est (h.cap s hs.1.le) (h.cap 0 le_rfl)).1 r
  exact j.trans ((mul_le_mul_of_nonneg_left l
    (mul_nonneg (by positivity) (integral_nonneg (w.total_nn b (f s))))).trans_eq (by ring))

end Horizon
end KacLandau
end
