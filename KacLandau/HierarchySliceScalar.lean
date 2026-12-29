import KacLandau.HierarchySliceLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Identifying weak slices with the space-time limit

Use dominated convergence separately for each spatial test. Cutting off
the time test on an arbitrary measurable set identifies the scalar limit
almost everywhere, without assuming joint measurability of the slices.
-/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

variable {U : ℕ → ℝ × Config n → ℝ} {Z F : ℝ × Config n → ℝ}

theorem scalar_identification (cap : ∀ j, Cap (times T) volume (U j) B)
    (b : Cap (times T) volume Z B)
    (l : L2Limit (times T) volume U Z)
    (lim : ∀ᵐ t ∂times T, WeakAt (fun j x => U j (t,x)) (fun x => F (t,x)))
    (g : Lp ℝ 2 (volume : Measure (Config n))) :
    pairAt volume F (fun z => g z.2) =ᵐ[times T] pairAt volume Z (fun z => g z.2) := by
  let G (z : ℝ × Config n) := g z.2
  have gi : MemLp G 2 ((times T).prod volume) := (Lp.memLp g).comp_snd _
  have test : MixedTest (times T) volume G :=
    ⟨gi.aestronglyMeasurable,ae_of_all _ fun _ => Lp.memLp _,integrable_const (√(∫ x, g x ^ 2))⟩
  have c : ∀ᵐ t ∂times T, Tendsto (fun j => pairAt volume (U j) G t) atTop
      (𝓝 (pairAt volume F G t)) := lim.mono fun _ e => e _ (Lp.memLp g)
  have m (j) := (pairing (cap j) test).1.aestronglyMeasurable
  have d := ae_all_iff.mpr fun j => (pairing (cap j) test).2
  have i : Integrable (pairAt volume F G) (times T) := by
    refine (test.norm.const_mul |B|).mono' (aestronglyMeasurable_of_tendsto_ae _ m c) ?_
    filter_upwards [c,d] with t ht dt
    exact le_of_tendsto' ht.norm dt
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i (pairing b test).1 ?_
  intro s hs _
  let J := (Prod.fst ⁻¹' s).indicator G
  have eq (a : ℝ × Config n → ℝ) :
      (∫ t, pairAt volume a J t ∂times T) = ∫ t in s, pairAt volume a G t ∂times T := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ s <;> simp [pairAt,J,indicator,ht]
  have v := l J (gi.indicator (hs.preimage measurable_fst))
  simp_rw [eq] at v
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun t => |B| * √(mass volume G t)) (fun j => (m j).restrict)
    (test.norm.const_mul _).integrableOn
    (fun j => ae_restrict_of_ae (pairing (cap j) test).2) (ae_restrict_of_ae c)) v


end KacLandau.Hierarchy.Bridge
end
