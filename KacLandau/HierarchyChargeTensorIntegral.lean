import KacLandau.HierarchyChargeTensorLocal

/-! # Integrating the shell error against arbitrary square-integrable tests -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

namespace Transport

theorem error_cont (d : Spatial γ P.val) (p : ∀ y, 0 < P y) (k : ℕ)
    (i : Fin n) (j l : Axis) : Continuous (error γ k P i j l) := by
  have a : Continuous (fun x : Config n => aBar γ P.val (x i) j l) :=
    (d.da j l).continuous.comp (continuous_apply _)
  have b : Continuous (dd (axis i j) (axis i l) (cutoff k)) :=
    ((((cutoff_smooth k).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      (by decide)).clm_apply continuous_const).clm_apply continuous_const
  have c := (dir_d (axis i j) (cutoff_smooth k)).continuous
  have u := (d.dx_diff l).continuous.div d.diff.continuous (fun x => (p x).ne')
  exact a.mul (b.add ((continuous_const.mul c).mul (u.comp (continuous_apply _))))

theorem error_compact (γ : ℝ) (k : ℕ) (P : PDF Velocity)
    (i : Fin n) (j l : Axis) : HasCompactSupport (error γ k P i j l) := by
  refine HasCompactSupport.intro (cutoff_compact k (n := n)) fun x h => ?_
  have e := vanish h
  simp [error,e.1,e.2]

theorem error_integral (d : Spatial γ P.val) (p : ∀ y, 0 < P y) (k : ℕ)
    {φ : Config n → ℝ} (i : MemLp φ 2 (law n P.prob)) :
    Integrable (fun x => (∑ j, ∑ a, ∑ l, error γ k P j a l x) * φ x) (law n P.prob) ∧
    (∫ x, (∑ j, ∑ a, ∑ l, error γ k P j a l x) * φ x ∂law n P.prob) = shellLinear γ k P φ := by
  let G (j : Fin n) (a l : Axis) (x : Config n) := error γ k P j a l x * φ x
  have u (j a l) : Integrable (G j a l) (law n P.prob) :=
    ((error_cont d p k j a l).memLp_of_hasCompactSupport (p := 2)
      (error_compact _ _ _ _ _ _)).integrable_mul i
  have v (j a) : Integrable (fun x => ∑ l, G j a l x) (law n P.prob) :=
    integrable_finsetSum univ fun l _ => u j a l
  have y (j) : Integrable (fun x => ∑ a, ∑ l, G j a l x) (law n P.prob) :=
    integrable_finsetSum univ fun a _ => v j a
  simp only [sum_mul]
  refine ⟨integrable_finsetSum _ (fun j _ => y j),?_⟩
  erw [integral_finsetSum _ (fun j _ => y j)]
  unfold shellLinear
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun a _ => v j a)]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun l _ => u j a l)]
  refine sum_congr rfl fun l _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold G error
  ring

end Transport

end KacLandau.Hierarchy.Exchange
end
