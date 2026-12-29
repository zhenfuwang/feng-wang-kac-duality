import KacLandau.Schwartz
import KacLandau.WeakTests
import KacLandau.Moment

/-!
# Initial trace in distributions and moments at positive times

Apply the moment inequality on [r,t], then let r go to zero. The initial
trace is required only against compactly supported smooth tests. The energy
identity controls the tails of the truncated moment tests.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

/-- The input solution before proving strong continuity at zero. -/
structure SmoothSolution (γ M : ℝ) (f : Curve) (a : ScalarField) extends C1Schwartz f a where
  lower : -3 ≤ γ
  upper : γ ≤ 1
  one : 1 ≤ M
  initial_cap : ∀ᵐ x, f 0 x ≤ M
  bounded : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x, f t x ≤ M
  normal : ∀ t, 0 ≤ t → NormalEnergy (f t)
  equation : ∀ t, 0 < t → ∀ v, a t v = landau γ (f t).val v
  trace : WeakTests f (𝓝[>] 0) (f 0)

namespace SmoothSolution
variable {γ M t : ℝ} {f : Curve} {a : ScalarField} (h : SmoothSolution γ M f a)
include h

theorem cap_all (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x, f t x ≤ M := by
  rcases ht.eq_or_lt with r|r
  · exact r ▸ h.initial_cap
  exact ae_of_all _ (h.cap h.bounded t r)

theorem test {g : Velocity → ℝ} (i : Integrable g) :
    Tendsto (fun t => ∫ x, g x ∂(f t).prob) (𝓝[>] 0) (𝓝 (∫ x, g x ∂(f 0).prob)) :=
  h.trace.extend (lt_of_lt_of_le zero_lt_one h.one)
    (eventually_mem_nhdsWithin.mono fun t ht => h.cap_all t (le_of_lt ht)) h.initial_cap i

theorem shift_ref {r : ℝ} (hr : 0 < r) :
    Reference γ (fun t => f (t+r)) (fun t => a (t+r)) :=
  ⟨h.regular_shift hr h.one h.bounded,h.lower,h.upper,
    fun _ ht => h.normal _ (add_nonneg ht hr.le),fun _ ht => h.equation _ (add_pos ht hr)⟩

theorem spatial (ht : 0 < t) : Spatial γ (f t).val := by
  have k := (h.shift_ref (half_pos ht)).spatial (half_pos ht)
  rwa [add_halves] at k

/-- Lower semicontinuity follows by truncating from below with integrable tests. -/
theorem lower_test {g : Velocity → ℝ} (i : Integrable g (f 0).prob)
    (m : Measurable g) (nn : ∀ x, 0 ≤ g x) {u : ℝ → ℝ} {B : ℝ}
    (d : Tendsto u (𝓝[>] 0) (𝓝 B))
    (k : ∀ᶠ r in 𝓝[>] (0:ℝ), Integrable g (f r).prob ∧ (∫ x, g x ∂(f r).prob) ≤ u r) :
    (∫ x, g x ∂(f 0).prob) ≤ B := by
  let v (n : ℕ) (x : Velocity) := min (g x) (n * decay x)
  have b (n) (x) : 0 ≤ v n x := le_min (nn x)
    (mul_nonneg (Nat.cast_nonneg _) (decay_pos x).le)
  have y (n) : Measurable (v n) := m.min (measurable_const.mul decay_cont.measurable)
  have s : Tendsto (fun n => ∫ x, v n x ∂(f 0).prob) atTop (𝓝 (∫ x, g x ∂(f 0).prob)) := by
    refine tendsto_integral_of_dominated_convergence g (fun n => (y n).aestronglyMeasurable)
      i (fun n => ae_of_all _ fun x => (Real.norm_of_nonneg (b n x)).le.trans
        (min_le_left _ _)) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
      (decay_pos x)).eventually (eventually_ge_atTop (g x))] with n hn
    exact (min_eq_left hn).symm
  apply le_of_tendsto' s
  intro n
  have j : Integrable (v n) := (decay_int.const_mul (n:ℝ)).mono_nonneg
    (y n).aestronglyMeasurable (ae_of_all _ (b n)) (ae_of_all _ fun _ => min_le_right _ _)
  refine le_of_tendsto_of_tendsto (h.test j) d ?_
  filter_upwards [k] with r hr
  exact (integral_mono_of_nonneg (ae_of_all _ (b n)) hr.1
    (ae_of_all _ fun _ => min_le_left _ _)).trans hr.2

theorem cut_bound (q : MomentCut) (ht : 0 ≤ t) :
    (∫ v, q.W v ∂(f t).prob) ≤ Real.exp (momentRate M * t) * ∫ v, q.W v ∂(f 0).prob := by
  rcases ht.eq_or_lt with e|e
  · subst t
    simp
  let C := q.d⁻¹ ^ q.q
  let g (v) := C * size v - q.W v
  have j (r) (hr : 0 ≤ r) : Integrable g (f r).prob :=
    ((h.normal r hr).size_int.const_mul _).sub' (q.W_int (h.normal r hr))
  have a0 (r) (hr : 0 ≤ r) :
      (∫ v, g v ∂(f r).prob) = C * 4 - ∫ v, q.W v ∂(f r).prob := by
    have m := h.normal r hr
    rw [show g = (fun v => C * size v - q.W v) from rfl,
      integral_sub (m.size_int.const_mul C) (q.W_int m),integral_const_mul,m.size_eq]
  let A := ∫ v, q.W v ∂(f t).prob
  let u := fun r => C * 4 - Real.exp (-(momentRate M * (t-r))) * A
  have d : ContinuousAt u 0 := by unfold u; fun_prop
  have z : ∀ᶠ r in 𝓝[>] (0:ℝ), Integrable g (f r).prob ∧ (∫ x, g x ∂(f r).prob) ≤ u r := by
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds e)] with r hr hrt
    have p : 0 < r := hr
    have b := (h.shift_ref p).cut_bound q (sub_nonneg.mpr (le_of_lt hrt))
      (fun s hs => h.cap_all _ (add_nonneg hs p.le))
    rw [sub_add_cancel,zero_add] at b
    refine ⟨j r p.le,?_⟩
    rw [a0 _ p.le]
    unfold u
    rw [Real.exp_neg]
    exact sub_le_sub_left ((inv_mul_le_iff₀ (Real.exp_pos _)).mpr b) _
  have k := h.lower_test (j 0 le_rfl)
    ((measurable_const.mul size_cont.measurable).sub q.growth_W.cont.measurable)
    (fun v => sub_nonneg.mpr (q.W_cap v)) d.continuousWithinAt z
  rw [a0 0 le_rfl] at k
  unfold u at k
  rw [sub_zero,Real.exp_neg] at k
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp (sub_le_sub_iff_left _ |>.mp k)

end SmoothSolution
end KacLandau
end
