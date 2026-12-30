import KacLandau.HierarchyIdentifyEdge

/-! # Integration of the hidden partner on the diagonal row -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

def point (γ : ℝ) (P : PDF Velocity) (ψ : Config n → ℝ) (i : Fin n) (x : Config n) :=
  contract (aBar γ P.val (x i)) (fun j l => dd (axis i j) (axis i l) ψ x) -
    cBar γ P.val (x i) * ψ x

theorem part_hess (h : ∀ y, 0 < P y) (s : Spatial γ P.val)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (i : Fin (n+1)) (x : Config n) (v : Velocity) (j l : Axis) :
    dd (axis i j) (axis i l) (product g).val (i.insertNth v x) =
      P.tensor n x * hess (part P g i x) v j l := by
  let E : Velocity →L[ℝ] Config (n+1) := ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Velocity) i
  let y := (i.insertNth v x : Config (n+1))
  have e (z : Velocity) : y + E z = i.insertNth (v+z) x := by
    funext r
    cases r using Fin.succAboveCases i
    · simp [y,E]
    · simp [y,E,Fin.succAbove_ne]
  have a : (fun z => product g (y + E z)) =
      fun z => P.tensor n x * part P g i x (v+z) := by
    funext z
    rw [e,product_part,part]
    have p := (tensor_pos h x).ne'
    field_simp
  have b := dd_comp (basis j) (basis l) 0 E
    (fun z => (E.hasFDerivAt (x := z)).const_add y) (by fun_prop) (product_smooth _ m)
  rw [a,map_zero,add_zero] at b
  have r : ContDiff ℝ 2 (fun z => part P g i x (v+z)) := (part_profile s m k i x).smooth.comp
    (contDiff_const.add contDiff_id)
  have c : ContDiff ℝ 2 (fun _ : Velocity => P.tensor n x) := contDiff_const
  change dd (E (basis j)) (E (basis l)) (product g).val y = _
  rw [← b,dd_mul _ _ _ c r,dd_plus _ (part_profile s m k i x).smooth,← dir_dir _ _ _ c]
  have u (b : Velocity) : dir b (fun _ => P.tensor n x) = fun _ => 0 := funext fun _ => by simp [dir]
  rw [u,u]
  simp [dir,hess]

theorem diagonal (h : ∀ y, 0 < P y) (s : Spatial γ P.val)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    (∫ y, kernel γ P g i ((y,v),x) ∂P.prob) =
      point γ P (product g).val i (i.insertNth v x) / P.tensor (n+1) (i.insertNth v x) := by
  have a : (∫ y, kernel γ P g i ((y,v),x) ∂P.prob) =
      (∫ y, mixedRaw γ (part P g i x) P.val v y) / P v := by
    rw [PDF.expect,← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [kernel]
    have r := (h y).ne'
    have t := (h v).ne'
    field_simp
  rw [a,s.mixed_raw_marginal,point,Fin.insertNth_apply_same,tensor_part,product_part]
  simp only [part_hess h s m k,contract]
  simp only [mul_left_comm _ (P.tensor n x),← mul_sum]
  dsimp only [part]
  have p := (tensor_pos h x).ne'
  have t := (h v).ne'
  field_simp

end KacLandau.Hierarchy.Exchange.Identify
end
