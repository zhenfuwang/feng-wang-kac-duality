import KacLandau.HierarchyIdentifyPair

/-! # Integration of the retained partner in the exchange row -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

theorem directed_test {W : Velocity → ℝ} (s : Spatial γ (fun y => P y * W y)) (v : Velocity) :
    (∫ y, W y * directedRatio γ P (v,y) ∂P.prob) =
      contract (aBar γ (fun y => P y * W y) v) (hess P.val v) / P v := by
  have k (i j : Axis) :
      Integrable (fun y => diffusion γ (v-y) i j * (P y * W y) * hess P.val v i j) :=
    ((s.ma i j).int' s.rap v).mul_const _
  have h (i : Axis) := integrable_finsetSum Finset.univ fun j _ => k i j
  rw [PDF.expect]
  have e (y) : P y * (W y * directedRatio γ P (v,y)) =
      (∑ i, ∑ j, diffusion γ (v-y) i j * (P y * W y) * hess P.val v i j) / P v := by
    simp only [directedRatio,directedHessian,contract,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [integral_div,integral_finsetSum _ fun i _ => h i]
  simp only [integral_finsetSum _ fun j _ => k _ j,integral_mul_const,aBar,convolve_eq,contract]

theorem exchange (h : ∀ y, 0 < P y) (s : Spatial γ P.val)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    (∫ y, kernel γ P g i ((v,y),x) ∂P.prob) =
      (∫ y, (quotient P g ∘ place i) (prependVelocity y x) * directedRatio γ P (v,y) ∂P.prob) -
        against γ P (split (quotient P g ∘ place i)) (x,v) := by
  have e : (∫ y, kernel γ P g i ((v,y),x) ∂P.prob) =
      (∫ y, mixedRaw γ P.val (part P g i x) v y) / P v := by
    rw [PDF.expect,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [kernel,mixed_flip γ (part P g i x) P.val]
    have r := (h y).ne'
    have t := (h v).ne'
    field_simp
  rw [e,(part_profile s m k i x).mixed_raw_marginal,directed_test ((regular s h m k i).2.2 x)]
  simp only [against,split,Function.comp_apply,place_insert,part_eq h]
  rw [sub_div,mul_div_cancel_right₀ _ (h v).ne']

end KacLandau.Hierarchy.Exchange.Identify
end
