import KacLandau.HierarchyPhysicalTest
import KacLandau.HierarchyPhysicalRepresentation

/-! # Distributional equations with the ordered source and zero terminal trace -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


/-- Linear distributional tests. Time cutoffs vanish near zero. For each
starting time r the ramp in Trace.Ramps adds the factor (t-r) on [r,T].
The spatial test ψ is integrated against Lebesgue measure. The duality
in the ordered source uses the moving law, so its test is ψ divided by
the product density. This definition has no auxiliary unknown fields. -/
def Distributional (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  ∀ n, ∀ η ξ : ℝ → ℝ, AbsolutelyContinuousOnInterval η 0 T →
    (∀ᵐ t ∂times T, HasDerivAt η (ξ t) t) →
    (∃ δ > 0, ∀ t ≤ δ, η t = 0 ∧ ξ t = 0) →
    (∃ B, ∀ t, ‖ξ t‖ ≤ B) →
    ∀ ψ : Config (n+1) → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    Trace.Ramps T (fun t => ∫ x, η t * v (n+1) t x * ψ x)
      (fun t => η t * functional γ f a v n t (fun x => ψ x / (f t).tensor (n+1) x) +
        action basisAt (fun i j => block γ f i j t) 0
          (fun x => (∑ l, cBar γ (f t).val (x l)) * (η t * v (n+1) t x) + ξ t * v (n+1) t x)
          (fun x => η t * v (n+1) t x) ψ) 0

theorem join_integrals (p : Positive f a) (ht : 0 < t) (d : Spatial γ (f t).val)
    {g u ψ : Config n → ℝ}
    (i : MemLp (fun x => √((f t).tensor n x) * g x) 2 volume)
    (j : MemLp (fun x => √((f t).tensor n x) * u x) 2 volume)
    (m : Continuous ψ) (k : HasCompactSupport ψ) (η ξ : ℝ) :
    η * (∫ x, g x * ψ x) + (∫ x, ((∑ l, cBar γ (f t).val (x l)) * (η * u x) +
      ξ * u x) * ψ x) =
    ∫ x, (η * g x + (∑ l, cBar γ (f t).val (x l)) * (η * u x) + ξ * u x) * ψ x := by
  let C (x : Config n) := (∑ l, cBar γ (f t).val (x l)) * η + ξ
  have c : Continuous C :=
    ((continuous_finsetSum _ fun l _ => d.dc.continuous.comp (continuous_apply l)).mul
      continuous_const).add continuous_const
  have r := (compact_mul p ht i m k).const_mul η
  have y := compact_mul p ht j (c.mul m) k.mul_left
  have e : (fun x => ((∑ l, cBar γ (f t).val (x l)) * (η * u x) + ξ * u x) * ψ x) =
      fun x => u x * (C x * ψ x) := by funext x; unfold C; ring
  simp only [Pi.mul_apply] at y
  rw [e,← integral_const_mul,← integral_add r y]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold C; ring)

theorem Distributional.weak (q : Distributional γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) : Weak γ T f a v := by
  intro n
  obtain ⟨g,j,r⟩ := represent h info mom tp sp m cap n
  refine ⟨g,j,r,?_⟩
  intro η ξ d b c l ψ y k
  have p := positive_reference h mom
  have z := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at z
  refine ramps_congr (q n η ξ d b c l ψ y k) EventuallyEq.rfl ?_
  filter_upwards [z,raw_source p r y.continuous k,(cap (n+1)).slices,
    slices_l2 (forcing_lp r j h info mom tp sp m cap)] with t ht rt it jt
  simp only [rt,action,← add_sub_assoc]
  rw [join_integrals p ht.1 (h.spatial ht.1) (g := g t) (u := v (n+1) t)
    jt it y.continuous k (η t) (ξ t)]

end Physical

end KacLandau.Hierarchy.Exchange
end
