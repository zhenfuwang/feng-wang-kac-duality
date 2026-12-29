import KacLandau.HierarchyTraceEnergy

/-!
# From the integrated variational equation to the energy class

All equations are tested on fixed spatial slices. Only time integrals
of the weak rate and the variation of the reference measure appear.
In particular no pointwise in time equation, no differentiability of
the energy and no integrability of its production are postulated.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {γ T M B : ℝ} {f : Curve} {C : Levels} {n : ℕ} {a : ScalarField}

theorem fixed_cont (h : Regular f a) {ψ : Config n → ℝ} (m : Measurable ψ)
    (b : ∀ x, ‖ψ x‖ ≤ B) :
    ContinuousOn (fun t => normSq (f t).prob ψ) (Icc 0 T) := by
  have v : ∀ x, ‖ψ x ^ 2‖ ≤ B^2 := fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (b x) 2
  have i (t : ℝ) : Integrable (fun x => (f t).tensor n x * ψ x ^ 2) :=
    ((f t).tensor n).int.mul_bdd (m.pow_const 2).aestronglyMeasurable (ae_of_all _ v)
  intro t ht
  have k := ((tensor_cont h.cont n t ht.1).mono_left
    (nhdsWithin_mono t (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0))).mul_const (B^2)
  rw [zero_mul] at k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) k
  simp only [normSq,← PDF.prob_tensor,PDF.expect,← integral_sub (i s) (i t),lOne,
    ← integral_mul_const]
  have j := (((f s).tensor n).int.sub ((f t).tensor n).int).abs
  refine norm_integral_le_of_norm_le (j.mul_const _) (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (v x)) (abs_nonneg _)

def frozenRate (γ : ℝ) (f : Curve) (a : ScalarField) (C : Levels) (n : ℕ) (s t : ℝ) :=
  weakRate γ (f t) (a t) (C n t) (C (n+2) t) (C n s)

def variation (f : Curve) (a : ScalarField) (C : Levels) (n : ℕ) (s t : ℝ) :=
  weightVariation (f t) (a t) (C n s) (C n s)

def corrected (γ : ℝ) (f : Curve) (a : ScalarField) (C : Levels) (n : ℕ) (s t : ℝ) :=
  2 * frozenRate γ f a C n s t - variation f a C n s t

/-- The equation can use absolutely continuous scalar versions, uniquely
fixed by the integrated tests. The bound in Diagonal concerns the
two-time pairing, before evaluating at coincident times. -/
structure Integrated (γ T : ℝ) (f : Curve) (a : ScalarField) (C : Levels) : Prop where
  slices : ∀ n, ∀ s ∈ Icc 0 T, Measurable (C n s) ∧ ∃ B : ℝ, ∀ x, ‖C n s x‖ ≤ B
  gradients : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    FiniteGradient γ (f t).prob (levelGradients C n t)
  weak : ∀ n, ∀ s ∈ Icc 0 T, ContinuousOn (testPair f C n (C n s)) (Icc 0 T)
  rate : ∀ n, ∀ s ∈ Icc 0 T, IntervalIntegrable (frozenRate γ f a C n s) volume 0 T
  weight : ∀ n, ∀ s ∈ Icc 0 T, IntervalIntegrable (variation f a C n s) volume 0 T
  test : ∀ n, ∀ s ∈ Icc 0 T, ∃ b, Ramps T (testPair f C n (C n s))
    (frozenRate γ f a C n s) b
  diagonal : ∀ n, Diagonal T (corrected γ f a C n)

theorem Integrated.frozen (u : Integrated γ T f a C) (h : Regular f a) :
    Frozen T f C (corrected γ f a C) := by
  refine ⟨?_,?_,fun n s hs => ((u.rate n s hs).const_mul 2).sub (u.weight n s hs),?_,u.diagonal⟩
  · intro n s hs t _
    obtain ⟨m,B,b⟩ := u.slices n s hs
    exact MemLp.of_bound m.aestronglyMeasurable B (ae_of_all _ b)
  · intro n s hs
    obtain ⟨m,_,b⟩ := u.slices n s hs
    exact (continuousOn_const.mul (u.weak n s hs)).sub (fixed_cont h m b)
  intro n s hs
  obtain ⟨m,_,b⟩ := u.slices n s hs
  obtain ⟨c,r⟩ := u.test n s hs
  refine ⟨2*c - normSq (f T).prob (C n s),?_⟩
  intro x hx
  have p := hx.1.trans hx.2
  have sub : uIcc x T ⊆ uIcc 0 T := uIcc_subset_uIcc
    (by rw [uIcc_of_le p.le]; exact Ioo_subset_Icc_self hx) (by simp)
  have i := (u.weight n s hs).mono_set sub
  have y := (fixed_cont (T := T) h m b).mono (Icc_subset_Icc_left hx.1.le)
  have w := ramp_finite hx.2 y
    (fun t ht => fixed_square h (hx.1.trans ht.1) m b) i
  have l : ContinuousOn (fun t => t-x) (uIcc x T) := (continuous_id.sub continuous_const).continuousOn
  have q := ((u.rate n s hs).mono_set sub).continuousOn_mul l
  have j : IntervalIntegrable (testPair f C n (C n s)) volume x T := ((u.weak n s hs).intervalIntegrable_of_Icc p.le).mono_set sub
  simp only [touch,corrected,mul_sub,mul_left_comm (_ - x) (2:ℝ),
    intervalIntegral.integral_sub (j.const_mul _) (y.intervalIntegrable_of_Icc hx.2.le),
    intervalIntegral.integral_sub (q.const_mul _) (i.continuousOn_mul l),
    intervalIntegral.integral_const_mul,r x hx,w]
  unfold variation
  ring

theorem Integrated.balance (u : Integrated γ T f a C) (h : Regular f a) (p : 0 < T) :
    EnergyBalance γ T f a C (levelGradients C) :=
  (u.frozen h).balance p u.gradients fun _ => ae_of_all _ fun _ => test_cancellation _ _ _ _ _

theorem Integrated.absolute (u : Integrated γ T f a C) (h : Regular f a) (p : 0 < T)
    (n : ℕ) : AbsolutelyContinuousOnInterval (levelEnergy f C n) 0 T :=
  (u.frozen h).absolute p n

/-- Positive levels need only the terminal test against the last
spatial slice. The trace follows from integrated time data. -/
theorem Integrated.zero_end (u : Integrated γ T f a C) (h : Regular f a) (p : 0 < T)
    (r : Ramps T (testPair f C n (C n T)) (frozenRate γ f a C n T) 0) :
    C n T =ᵐ[law n (f T).prob] 0 := by
  have m := right_mem_Icc.mpr p.le
  have z := r.pointwise p (u.weak n T m) (u.rate n T m) m
  simp only [testPair,← sq,version_end] at z
  have j := ((u.balance h p).spatial n T m).integrable_sq
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) j).mp z] with x hx
  exact sq_eq_zero_iff.mp hx

end KacLandau.Hierarchy.Trace
end
