import KacLandau.HierarchyPhysicalBound
import KacLandau.HierarchyMollInterior

/-!
# Multiplication by the physical Landau coefficients

Joint continuity on a clamped positive-time strip suffices for local
square integrability of both products in the hierarchy equation. The
scalar term is the divergence of the drift, also at the Coulomb exponent.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge.Moll

variable {γ M s T : ℝ} {f : Curve} {a : ScalarField}

/-- Local fields are stable under any jointly continuous multiplier. -/
theorem continuous_local {n : ℕ} {u v : ℝ → Config n → ℝ}
    (p : LocalField T u) (c : Continuous (Function.uncurry v)) :
    LocalField T (fun t x => v t x * u t x) := by
  have y (t : ℝ) : Continuous (v t) :=
    c.comp (show Continuous (fun x : Config n => (t,x)) by fun_prop)
  have m (t : ℝ) : LocallyIntegrable (fun x => v t x * u t x) volume :=
    (p.slices t).continuous_mul (y t)
  refine ⟨m,fun ψ d k => ?_⟩
  have q := p.on_compact ψ d k
  have e : (fun t x => ψ x * (v t x * u t x)) =
      fun t x => v t x * (ψ x * u t x) := by funext t x; ring
  have g : Measurable (Function.uncurry (fun t x => ψ x * (v t x * u t x))) := by
    rw [e]
    exact c.measurable.mul q.joint
  refine ⟨g,?_,fun t => (m t).integrable_smul_left_of_hasCompactSupport d k⟩
  have b := (isCompact_Icc (a := 0) (b := T)).prod k.isCompact
  obtain ⟨C,z⟩ := b.exists_bound_of_continuousOn c.continuousOn
  refine (q.lp.const_smul C).mono g.aestronglyMeasurable ?_
  have l : ∀ᵐ t ∂times T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae l] with x hx
  rw [e]
  simp only [Function.uncurry,Pi.smul_apply,smul_eq_mul]
  by_cases j : x.2 ∈ tsupport ψ
  · rw [norm_mul,norm_mul C,Real.norm_eq_abs C]
    exact mul_le_mul_of_nonneg_right ((z x ⟨hx,j⟩).trans (le_abs_self C)) (norm_nonneg (ψ x.2 * u x.1 x.2))
  simp [image_eq_zero_of_notMem_tsupport j]

theorem matrix_continuous (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) {n : ℕ} (i j : Index n) :
    Continuous (fun z : ℝ × Config n => block γ f i j (max s (min z.1 T)) z.2) := by
  by_cases e : i.1 = j.1
  · simp only [block,ite_eq_left e]
    have c := (PhysicalBound.joint_convolution h mom hs st
      (diffusion_mild i.2 j.2 h.lower h.upper)).2.1
    exact c.comp (show Continuous (fun z : ℝ × Config n => (z.1,z.2 i.1)) by fun_prop)
  simp only [block,ite_eq_right e]
  exact continuous_const

theorem scalar_continuous (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) :
    Continuous (fun z : ℝ × Velocity => cBar γ (f (max s (min z.1 T))).val z.2) := by
  have d (i : Axis) : Continuous (fun z : ℝ × Velocity =>
      dx i (fun y => bBar γ (f (max s (min z.1 T))).val y i) z.2) :=
    ((PhysicalBound.joint_convolution h mom hs st
      (drift_mild i h.lower h.upper)).2.2).clm_apply continuous_const
  refine (continuous_finsetSum Finset.univ (fun i _ => d i)).congr fun z => ?_
  exact (h.spatial (hs.trans_le (le_max_left s (min z.1 T)))).divB _

theorem matrix_local (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) {n : ℕ} {u : ℝ → Config n → ℝ} (p : LocalField T u)
    (i j : Index n) :
    LocalField T (fun t x => block γ f i j (max s (min t T)) x * u t x) :=
  continuous_local p (v := fun t => block γ f i j (max s (min t T)))
    (matrix_continuous h mom hs st i j)

theorem scalar_local (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) {n : ℕ} {u : ℝ → Config n → ℝ} (p : LocalField T u) :
    LocalField T (fun t x => (∑ l, cBar γ (f (max s (min t T))).val (x l)) * u t x) := by
  refine continuous_local p (v := fun t x =>
    ∑ l, cBar γ (f (max s (min t T))).val (x l)) ?_
  exact continuous_finsetSum _ fun l _ => (scalar_continuous h mom hs st).comp
    (show Continuous (fun z : ℝ × Config n => (z.1,z.2 l)) by fun_prop)

end KacLandau.Hierarchy.Exchange.Physical
end
