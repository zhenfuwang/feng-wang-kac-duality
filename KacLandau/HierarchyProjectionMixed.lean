import KacLandau.HierarchyProjectionField

/-! # Projection errors against arbitrary fixed mixed tests -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
open Scaling
include e

theorem Exhaustive.mixed (sp : Rows.Spatial f T v)
    (cap : Cap (times T) volume (lift f (v n)) A)
    (g : ℝ → Config n → ℝ) (u : MixedTest (times T) volume (lift f g)) :
    Tendsto (fun j => ∫ t, Compactness.timePair f (D.project l j) g t ∂times T)
      atTop (𝓝 (∫ t, Compactness.timePair f (v n) g t ∂times T)) := by
  have a (j) : Cap (times T) volume (lift f (D.project l j)) A :=
    (D.frames l j).cap_proj p.toRegular
      ((D.frames l j).projection p.toRegular (e.nonsingular l j)) sp cap
  simp_rw [lift_pair]
  refine tendsto_integral_of_dominated_convergence (fun t => |A| * √(mass volume (lift f g) t))
    (fun j => (pairing (a j) u).1.aestronglyMeasurable)
    (u.norm.const_mul _) (fun j => (pairing (a j) u).2) ?_
  filter_upwards [cap.slices,ae_all_iff.mpr fun j => (a j).slices,u.slices,e.strong l sp cap]
    with t k r z b
  let x := fun y => lift f (v n) (t,y)
  let y (j) := fun w => lift f (D.project l j) (t,w)
  let h := fun w => lift f g (t,w)
  have d (j) : (∫ w, (x w - y j w)^2) = normSq (f t).prob (v n t - D.project l j t) := by
    unfold x y lift normSq
    rw [← PDF.prob_tensor,PDF.expect]
    simp only [Pi.sub_apply,← mul_sub,mul_pow,Real.sq_sqrt (((f t).tensor n).nonneg _)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have m := b.sqrt.mul_const (√(∫ w, h w ^ 2))
  rw [Real.sqrt_zero,zero_mul] at m
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) m
  rw [dist_comm,Real.dist_eq,← d]
  change |(∫ w, x w * h w) - ∫ w, y j w * h w| ≤ _
  rw [← integral_sub (f := fun w => x w * h w) (g := fun w => y j w * h w)
    (k.integrable_mul z) ((r j).integrable_mul z)]
  simp only [← sub_mul]
  exact Frame.pairing_bound (k.sub (r j)) z

omit e in
theorem projection_terms {R : ℕ} {G : Rows.Fields R}
    (D : ∀ n, System f T n) (q : ∀ n, Nonempty (Exhaustive p (D n)))
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (g : Rows.Admissible f T G) (b c : Fin R) (S : Labels R) (i : Term)
    (w : ℕ → Levels)
    (levels : ∀ n, (∀ j, w j n = v n) ∨
      ∃ l : LocalLimit γ T f a v n, ∀ j, w j n = (D n).project l j) :
    Tendsto (fun j => Rows.termsOf b c S (Rows.table f T G (w j)) i)
      atTop (𝓝 (Rows.termsOf b c S (Rows.table f T G v) i)) := by
  have r : Tendsto (fun j => Rows.table f T G (w j)) atTop (𝓝 (Rows.table f T G v)) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun s => ?_
    simp only [Rows.table]
    rcases levels s.card with e|⟨d,e⟩
    · simp_rw [e]
      exact tendsto_const_nhds
    simp_rw [e]
    exact (q _).some.mixed d sp (cap _) _ (g k s)
  exact ((Rows.continuous b c S i).tendsto _).comp r

end KacLandau.Hierarchy.Bridge
end
