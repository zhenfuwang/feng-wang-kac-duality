import KacLandau.HierarchyKernelMeas
import KacLandau.HierarchyKernelContinuity

/-!
# The two kernel terms in the projected energy

The projection occurs in both slots of the same-level term. The level
two steps higher stays fixed as in the projected energy identity.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T : ℝ} {f : Curve} {a : ScalarField} {n : ℕ} {v : Levels}

def kernelPart (γ : ℝ) (f : Curve) (a : ScalarField) (b c : ℝ)
    (u : ℝ → Config n → ℝ) (d : ℝ → Config (n+2) → ℝ) (t : ℝ) :=
  b * sameLevel (f t).prob (directedKernel γ (f t) (a t)) (u t) +
  c * higherLevel (f t).prob (directedKernel γ (f t) (a t)) (u t) (d t)

theorem kernel_meas (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    {u : ℝ → Config n → ℝ} {d : ℝ → Config (n+2) → ℝ}
    (i : Rows.Joint u) (j : Rows.Joint d) (b c : ℝ) :
    AEStronglyMeasurable (kernelPart γ f a b c u d) (volume.restrict (Ioc 0 T)) := by
  have k := (((same_meas h mom i).const_mul b).add
    ((higher_meas h mom i j).const_mul c)).comp posTime_meas
  refine k.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.comp_apply,Pi.add_apply,posTime_eq ht.1,kernelPart]

section
variable {μ : Measure Velocity} [IsProbabilityMeasure μ] {V : Velocity × Velocity → ℝ}
    {u : Config n → ℝ} {w : ℕ → Config n → ℝ} {d : Config (n+2) → ℝ}

theorem kernel_dom (k : MemLp V 2 (μ.prod μ)) (i : MemLp u 2 (law n μ))
    (j : MemLp d 2 (law (n+2) μ)) (y : normSq μ u ≤ A^2) (z : normSq μ d ≤ A^2)
    (b c : ℝ) :
    |b * sameLevel μ V u + c * higherLevel μ V u d| ≤
      rate μ V * ((|b| + |c|) * A^2) := by
  have p : 0 ≤ rate μ V := Real.sqrt_nonneg _
  have q := (sameLevel_bound k i).trans (mul_le_mul_of_nonneg_left y p)
  have y' : 0 ≤ normSq μ d := integral_nonneg fun _ => sq_nonneg _
  have r : √(normSq μ u * normSq μ d) ≤ A^2 :=
    (Real.sqrt_le_sqrt (mul_le_mul y z y' (sq_nonneg _))).trans_eq
      (by rw [← sq,Real.sqrt_sq (sq_nonneg A)])
  have l := (higherLevel_bound k i j).trans (mul_le_mul_of_nonneg_left r p)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |b| * (rate μ V * A^2) + |c| * (rate μ V * A^2) :=
      add_le_add (mul_le_mul_of_nonneg_left q (abs_nonneg _))
        (mul_le_mul_of_nonneg_left l (abs_nonneg _))
    _ = _ := by ring

theorem kernel_pointwise (k : MemLp V 2 (μ.prod μ)) (i : MemLp u 2 (law n μ))
    (j : MemLp d 2 (law (n+2) μ)) (s : ∀ l, MemLp (w l) 2 (law n μ))
    (z : ∀ l, normSq μ (w l) ≤ A^2)
    (lim : Tendsto (fun l => normSq μ (u - w l)) atTop (𝓝 0)) (b c : ℝ) :
    Tendsto (fun l => b * sameLevel μ V (w l) + c * higherLevel μ V (w l) d)
      atTop (𝓝 (b * sameLevel μ V u + c * higherLevel μ V u d)) := by
  have p : 0 ≤ rate μ V := Real.sqrt_nonneg _
  have s₁ : Tendsto (fun l => sameLevel μ V (w l)) atTop (𝓝 (sameLevel μ V u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e := lim.sqrt.const_mul (rate μ V * (√(normSq μ u) + |A|))
    rw [Real.sqrt_zero,mul_zero] at e
    refine squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) e
    rw [dist_comm,Real.dist_eq]
    have a := Real.sqrt_le_sqrt (z l)
    rw [Real.sqrt_sq_eq_abs] at a
    exact (same_diff k i (s l)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) p) (Real.sqrt_nonneg _))
  have s₂ : Tendsto (fun l => higherLevel μ V (w l) d) atTop (𝓝 (higherLevel μ V u d)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have e := lim.sqrt.const_mul (rate μ V * √(normSq μ d))
    rw [Real.sqrt_zero,mul_zero] at e
    refine squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) e
    rw [dist_comm,Real.dist_eq]
    exact higher_diff k i (s l) j
  exact (s₁.const_mul b).add (s₂.const_mul c)
end

end KacLandau.Hierarchy.Bridge
end
