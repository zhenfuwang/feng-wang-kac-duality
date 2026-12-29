import KacLandau.ProductBounds
import KacLandau.TensorTime
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Schwartz seminorms on compact subintervals of positive time -/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ContDiff
namespace KacLandau

structure TimeRapid {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → Velocity → E) : Prop where
  space : ∀ t, 0 < t → Continuous (f t)
  time : ∀ t, 0 < t → ∀ x, ContinuousAt (fun s => f s x) t
  bound : ∀ k : ℕ, ∀ l : ℝ, 0 < l → ∀ r : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Icc l r, ∀ x, ‖f t x‖ ≤ C / size x ^ k

namespace TimeRapid

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : ℝ → Velocity → E} {u v : ℝ → Velocity → ℝ} {G : Velocity → ℝ} {t : ℝ}

theorem at_time (a : TimeRapid f) (h : 0 < t) : Rapid (f t) := by
  refine ⟨a.space _ h,fun k => ?_⟩
  obtain ⟨C,hC,b⟩ := a.bound k t h t
  exact ⟨C,hC,b _ (left_mem_Icc.mpr le_rfl)⟩

theorem dom (a : TimeRapid f) (h : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (t/2) (t+1), ∀ x, ‖f s x‖ ≤ C * decay x := by
  simpa only [decay,← mul_div_assoc,mul_one] using a.bound 2 (t/2) (by linarith) (t+1)

theorem major (a : TimeRapid f) {g : ℝ → Velocity → F}
    (c : ∀ t, 0 < t → Continuous (g t))
    (d : ∀ t, 0 < t → ∀ x, ContinuousAt (fun s => g s x) t)
    (e : ∀ t, 0 < t → ∀ x, ‖g t x‖ ≤ ‖f t x‖) : TimeRapid g := by
  refine ⟨c,d,fun k l hl r => ?_⟩
  obtain ⟨C,hC,b⟩ := a.bound k l hl r
  exact ⟨C,hC,fun s h x => (e _ (hl.trans_le h.1) x).trans (b s h x)⟩

theorem add (a : TimeRapid f) (b : TimeRapid g) :
    TimeRapid (fun s x => f s x + g s x) := by
  refine ⟨fun s h => (a.space s h).add (b.space _ h),
    fun s h x => (a.time s h x).add (b.time _ h x),fun k l hl r => ?_⟩
  obtain ⟨A,hA,c⟩ := a.bound k l hl r
  obtain ⟨B,hB,d⟩ := b.bound k l hl r
  exact ⟨A+B,add_nonneg hA hB,fun s h x => (norm_add_le _ _).trans <|
    (add_le_add (c s h x) (d s h x)).trans_eq (add_div _ _ _).symm⟩

theorem neg (a : TimeRapid f) : TimeRapid (fun s x => -f s x) :=
  a.major (fun s h => (a.space s h).neg) (fun s h x => (a.time s h x).neg)
    (fun _ _ _ => (norm_neg _).le)

theorem sub (a : TimeRapid f) (b : TimeRapid g) :
    TimeRapid (fun s x => f s x - g s x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem norm (a : TimeRapid f) : TimeRapid (fun s x => ‖f s x‖) :=
  a.major (fun s h => (a.space s h).norm) (fun s h x => (a.time s h x).norm)
    (fun _ _ _ => (norm_norm _).le)

theorem mul_growth (a : TimeRapid u) (b : Growth G) :
    TimeRapid (fun s x => u s x * G x) := by
  obtain ⟨m,B,hB,d⟩ := b.bound
  refine ⟨fun s h => (a.space s h).mul b.cont,
    fun s h x => (a.time s h x).mul continuousAt_const,fun k l hl r => ?_⟩
  obtain ⟨A,hA,c⟩ := a.bound (k+m) l hl r
  refine ⟨A*B,mul_nonneg hA hB,fun s h x => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (c s h x) (d x) (norm_nonneg _) ((norm_nonneg _).trans (c s h x))).trans_eq ?_
  have y := (size_pos x).ne'
  rw [pow_add]
  field_simp

theorem mul (a : TimeRapid u) (b : TimeRapid v) :
    TimeRapid (fun s x => u s x * v s x) := by
  refine ⟨fun s h => (a.space s h).mul (b.space _ h),
    fun s h x => (a.time s h x).mul (b.time _ h x),fun k l hl r => ?_⟩
  obtain ⟨A,hA,c⟩ := a.bound k l hl r
  obtain ⟨B,hB,d⟩ := b.bound 0 l hl r
  refine ⟨A*B,mul_nonneg hA hB,fun s h x => ?_⟩
  rw [norm_mul,mul_div_right_comm]
  exact mul_le_mul (c s h x) (by simpa using d s h x) (norm_nonneg _)
    ((norm_nonneg _).trans (c s h x))

theorem sq (a : TimeRapid u) : TimeRapid (fun s x => u s x ^ 2) := by
  simpa only [_root_.sq] using a.mul a

theorem div (a : TimeRapid u) (b : TimeRapid v) {ε : ℝ} (p : 0 < ε)
    (nn : ∀ s x, 0 ≤ v s x) : TimeRapid (fun s x => u s x / (v s x + ε)) := by
  have e (s x) := add_pos_of_nonneg_of_pos (nn s x) p
  apply (a.mul_growth (growth_const ε⁻¹)).major
  · intro s h
    exact (a.space _ h).div ((b.space _ h).add continuous_const) (fun x => (e s x).ne')
  · intro s h x
    exact (a.time _ h x).div ((b.time _ h x).add continuousAt_const) (e s x).ne'
  · intro s h x
    rw [norm_div,norm_mul,Real.norm_of_nonneg (e s x).le,norm_inv,Real.norm_of_nonneg p.le,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) p (le_add_of_nonneg_left (nn s x))

theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F]
    {L : ℝ → Velocity → E →L[ℝ] F} (a : TimeRapid L) (v : E) :
    TimeRapid (fun s x => L s x v) := by
  refine ((a.norm).mul_growth (growth_const ‖v‖)).major
    (fun s h => (a.space s h).clm_apply continuous_const)
    (fun s h x => (a.time s h x).clm_apply continuousAt_const) ?_
  intro s h x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖L s x‖ * ‖v‖)]
  exact (L s x).le_opNorm v

theorem integral_cont (a : TimeRapid u) (h : 0 < t) :
    ContinuousAt (fun s => ∫ x, u s x) t := by
  obtain ⟨C,_,b⟩ := a.dom h
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ (decay_int.const_mul C) (ae_of_all _ fun x => a.time t h x)
  · filter_upwards [lt_mem_nhds h] with s hs
    exact (a.space _ hs).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : t/2 < t) (by linarith : t < t+1)] with s hs
    exact ae_of_all _ (b s hs)

theorem integral_deriv (a : TimeRapid u) (b : TimeRapid v)
    (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun r => u r x) (v s x) s) (h : 0 < t) :
    HasDerivAt (fun s => ∫ x, u s x) (∫ x, v t x) t := by
  obtain ⟨C,_,k⟩ := b.dom h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u) (F' := v)
    (Icc_mem_nhds (by linarith : t/2 < t) (by linarith : t < t+1)) ?_
    (a.at_time h).integrable (b.space _ h).aestronglyMeasurable
    (ae_of_all _ fun x s hs => k s hs x) (decay_int.const_mul C)
    (ae_of_all _ fun x s hs => d s (by linarith [hs.1]) x)).2
  filter_upwards [lt_mem_nhds h] with s hs
  exact (a.space _ hs).aestronglyMeasurable

end TimeRapid
end KacLandau
end
