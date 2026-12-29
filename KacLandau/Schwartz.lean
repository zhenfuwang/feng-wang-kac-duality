import KacLandau.Regular
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# From a C¹ curve in the Schwartz space to uniform seminorm estimates

We use the locally convex topology of mathlib's Schwartz space. Differentiation
in time is the topological vector space derivative. In particular no estimates on
spatial derivatives at the initial time are part of the input.
-/

noncomputable section
open MeasureTheory Filter Set SchwartzMap
open scoped Topology ContDiff
namespace KacLandau

theorem TimeRapid.congr {E : Type*} [NormedAddCommGroup E] {u v : ℝ → Velocity → E}
    (h : TimeRapid u) (eq : ∀ t, 0 < t → u t = v t) : TimeRapid v := by
  refine h.major (fun t ht => (eq t ht) ▸ h.space _ ht) ?_ (fun t ht x => by rw [eq t ht])
  intro t ht x
  apply (h.time t ht x).congr
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [eq s hs]

namespace SchwartzTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def atPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Velocity) :
    𝓢(Velocity,E) →L[ℝ] E :=
  mkCLMtoNormedSpace (σ := RingHom.id ℝ) (fun u => u x) (fun _ _ => rfl) (fun _ _ => rfl)
    ⟨{(0,0)},1,zero_le_one,fun u => by
      simpa [schwartzSeminormFamily] using SchwartzMap.norm_le_seminorm ℝ u x⟩

theorem apply_deriv {S : ℝ → 𝓢(Velocity,ℝ)} {t : ℝ} {D : 𝓢(Velocity,ℝ)}
    (h : HasDerivAt S D t) (L : 𝓢(Velocity,ℝ) →L[ℝ] ℝ) :
    HasDerivAt (fun s => L (S s)) (L D) t := by
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
  simpa only [Function.comp_def, map_sub, ContinuousLinearMap.toSpanSingleton_apply, map_smul]
    using L.isBigOTVS_comp.trans_isLittleOTVS h.hasFDerivAt.isLittleOTVS

theorem bound {u : ℝ → 𝓢(Velocity,E)} (c : ContinuousOn u (Ioi 0))
    (l : ℝ) (hl : 0 < l) (r : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc l r, SchwartzMap.seminorm ℝ k 0 (u t) ≤ B := by
  have s : Continuous (SchwartzMap.seminorm ℝ k 0 : 𝓢(Velocity,E) → ℝ) :=
    (schwartz_withSeminorms ℝ Velocity E).continuous_seminorm (k,0)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    ((s.comp_continuousOn c).mono (show Icc l r ⊆ Ioi 0 from fun _ hx => hl.trans_le hx.1))
  exact ⟨max B 0,le_max_right _ _,fun t ht => (hB (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩

theorem rapid {u : ℝ → 𝓢(Velocity,E)} (c : ContinuousOn u (Ioi 0)) :
    TimeRapid (fun s => (u s : Velocity → E)) := by
  refine ⟨fun t _ => (u t).continuous,fun t ht x =>
    (atPoint E x).continuous.continuousAt.comp (c.continuousAt (Ioi_mem_nhds ht)),
    fun k l hl r => ?_⟩
  obtain ⟨A,ha,q⟩ := bound c l hl r 0
  obtain ⟨B,hb,d⟩ := bound c l hl r (2*k)
  refine ⟨2^k*(A+B),by positivity,fun s hs x => ?_⟩
  rw [le_div_iff₀ (pow_pos (size_pos x) k),mul_comm]
  unfold size kinetic
  rcases le_total (‖x‖^2) 1 with h|h
  · refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
      (((SchwartzMap.norm_le_seminorm ℝ _ x).trans (q s hs)).trans
        (le_add_of_nonneg_right hb)) (norm_nonneg _) (by positivity)
  · calc
      _ ≤ (2*‖x‖^2)^k * ‖u s x‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow,← pow_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((norm_pow_mul_le_seminorm ℝ _ _ _).trans (d s hs)).trans
            (le_add_of_nonneg_left ha)) (by positivity)

end SchwartzTime
/-- A C¹ path on the open positive half-line, with values in the Schwartz
space. The representatives at nonpositive times are immaterial. -/
structure C1Schwartz (f : Curve) (a : ScalarField) where
  S : ℝ → 𝓢(Velocity,ℝ)
  D : ℝ → 𝓢(Velocity,ℝ)
  value : ∀ t, 0 < t → (S t : Velocity → ℝ) = (f t).val
  dot : ∀ t, 0 < t → (D t : Velocity → ℝ) = a t
  diff : ∀ t, 0 < t → HasDerivAt S (D t) t
  cont : ContinuousOn D (Ioi 0)

namespace C1Schwartz

open SchwartzTime
variable {f : Curve} {a : ScalarField} (c : C1Schwartz f a)

theorem continuous : ContinuousOn c.S (Ioi 0) :=
  fun t ht => (c.diff t ht).hasFDerivAt.continuousAt.continuousWithinAt

include c

theorem rapid_f : TimeRapid (fun t => (f t).val) :=
  (rapid c.continuous).congr c.value

theorem rapid_a : TimeRapid a := (rapid c.cont).congr c.dot

theorem point (t : ℝ) (ht : 0 < t) (x : Velocity) :
    HasDerivAt (fun s => f s x) (a t x) t := by
  rw [← c.dot t ht]
  refine (apply_deriv (c.diff t ht) (atPoint ℝ x)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact congrFun (c.value s hs).symm x

theorem mixed (t : ℝ) (ht : 0 < t) (x : Velocity) (i : Axis) :
    HasDerivAt (fun s => grad (f s).val x i) (grad (a t) x i) t := by
  rw [← c.dot t ht]
  let L := ((atPoint ℝ x).comp (SchwartzMap.evalCLM ℝ Velocity ℝ (basis i))).comp
    (fderivCLM ℝ Velocity ℝ)
  refine (apply_deriv (c.diff t ht) L).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [← c.value s hs]
  rfl

theorem third (i j : Axis) :
    TimeRapid (fun s => fderiv ℝ (fun v => hess (f s).val v i j)) := by
  have d₁ := (fderivCLM ℝ Velocity ℝ).continuous.comp_continuousOn c.continuous
  have d₂ := (fderivCLM ℝ Velocity _).continuous.comp_continuousOn d₁
  have u := (SchwartzMap.evalCLM ℝ Velocity _ (basis i)).continuous.comp_continuousOn d₂
  have v := (SchwartzMap.evalCLM ℝ Velocity ℝ (basis j)).continuous.comp_continuousOn u
  refine (rapid ((fderivCLM ℝ Velocity _).continuous.comp_continuousOn v)).congr ?_
  intro t ht
  rw [← c.value t ht]
  rfl

theorem regular (trace : L1ContinuousOn (fun t => (f t).val) (Ici 0))
    (cap : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, 0 ≤ t → ∀ᵐ x, f t x ≤ M) : Regular f a := by
  have d := (fderivCLM ℝ Velocity ℝ).continuous.comp_continuousOn c.continuous
  refine ⟨trace,cap,?_,?_,c.rapid_f,?_,?_,c.third,c.rapid_a,?_,c.point,c.mixed⟩
  · intro t ht
    rw [← c.value t ht]
    exact (c.S t).smooth ⊤
  · intro t ht
    rw [← c.dot t ht]
    exact (c.D t).smooth ⊤
  · exact (rapid d).congr fun t ht => congrArg (fderiv ℝ) (c.value t ht)
  · refine (rapid ((fderivCLM ℝ Velocity _).continuous.comp_continuousOn d)).congr ?_
    exact fun t ht => congrArg (fun g => fderiv ℝ (fderiv ℝ g)) (c.value t ht)
  · refine (rapid ((fderivCLM ℝ Velocity _).continuous.comp_continuousOn c.cont)).congr ?_
    exact fun t ht => congrArg (fderiv ℝ) (c.dot t ht)

theorem lOne_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => lOne ((f s).val - (f t).val)) (𝓝 t) (𝓝 0) := by
  have k : TimeRapid (fun _ => (f t).val) := by
    refine ⟨fun _ _ => c.rapid_f.space _ ht,fun _ _ _ => continuousAt_const,fun n _ _ _ => ?_⟩
    obtain ⟨C,hC,b⟩ := c.rapid_f.bound n t ht t
    exact ⟨C,hC,fun _ _ => b t (left_mem_Icc.mpr le_rfl)⟩
  simpa [ContinuousAt,lOne,Real.norm_eq_abs] using
    (c.rapid_f.sub k).norm.integral_cont ht

theorem cap {M : ℝ} (e : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x, f t x ≤ M)
    (t : ℝ) (ht : 0 < t) (x : Velocity) : f t x ≤ M := by
  have h : ContinuousOn (fun s => f s x) (Ioi 0) :=
    fun s hs => (c.rapid_f.time s hs x).continuousWithinAt
  have d : (fun s => min (f s x) M) =ᵐ[volume.restrict (Ioi (0:ℝ))] fun s => f s x := by
    filter_upwards [e,ae_restrict_mem measurableSet_Ioi] with s hs hpos
    have u := c.rapid_f.space _ hpos
    exact congrFun (Measure.eq_of_ae_eq (μ := volume)
      (hs.mono fun _ hv => min_eq_left hv) (u.min continuous_const) u) x
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq d (h.inf continuousOn_const) h
    (by rw [isOpen_Ioi.interior_eq]; exact subset_closure) ht)

omit c in
theorem shift_deriv {S : ℝ → 𝓢(Velocity,ℝ)} {t r : ℝ} {D : 𝓢(Velocity,ℝ)}
    (h : HasDerivAt S D (t+r)) : HasDerivAt (fun s => S (s+r)) D t := by
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
  simpa only [Function.comp_def,add_sub_add_right_eq_sub] using
    h.hasFDerivAt.isLittleOTVS.comp_tendsto
      (show Tendsto (fun s => s+r) (𝓝 t) (𝓝 (t+r)) from (continuousAt_id.add_const r))

def shift {r : ℝ} (hr : 0 < r) :
    C1Schwartz (fun t => f (t+r)) (fun t => a (t+r)) where
  S t := c.S (t+r)
  D t := c.D (t+r)
  value _ ht := c.value _ (add_pos ht hr)
  dot _ ht := c.dot _ (add_pos ht hr)
  diff _ ht := shift_deriv (c.diff _ (add_pos ht hr))
  cont := c.cont.comp (continuous_id.add_const r).continuousOn (fun _ ht => add_pos ht hr)

theorem regular_shift {r : ℝ} (hr : 0 < r) {M : ℝ} (hm : 1 ≤ M)
    (he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x, f t x ≤ M) :
    Regular (fun s => f (s+r)) (fun s => a (s+r)) := by
  refine (c.shift hr).regular ?_ ⟨M,hm,fun t ht =>
    ae_of_all _ (c.cap he _ (add_pos_of_nonneg_of_pos ht hr))⟩
  intro t ht
  exact (c.lOne_pos (add_pos_of_nonneg_of_pos ht hr)).comp
    (continuous_id.add_const r).continuousWithinAt

end C1Schwartz

end KacLandau
end
