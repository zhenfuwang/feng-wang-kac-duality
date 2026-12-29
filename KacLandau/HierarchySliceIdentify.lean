import KacLandau.HierarchySliceScalar
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # A common exceptional set for the identified slices -/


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

open TopologicalSpace

theorem spatial_identification (cap : ∀ j, Cap (times T) volume (U j) B)
    (b : Cap (times T) volume Z B)
    (l : L2Limit (times T) volume U Z)
    (i : ∀ᵐ t ∂times T, MemLp (fun x => F (t,x)) 2)
    (lim : ∀ᵐ t ∂times T, WeakAt (fun j x => U j (t,x)) (fun x => F (t,x))) :
    ∀ᵐ t ∂times T, (fun x => F (t,x)) =ᵐ[volume] (fun x => Z (t,x)) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let H : Type := Lp ℝ 2 (volume : Measure (Config n))
  have e := ae_all_iff.mpr fun j =>
    scalar_identification cap b l lim (denseSeq H j)
  filter_upwards [i,b.slices,e] with t it jt ht
  let x : H := it.toLp _
  let y : H := jt.toLp _
  have eq : (fun g : H => ⟪x,g⟫) = (fun g : H => ⟪y,g⟫) := by
    refine (denseRange_denseSeq H).equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext fun j => ?_)
    change ⟪x,denseSeq H j⟫ = ⟪y,denseSeq H j⟫
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((ht j).trans ?_)
    · exact integral_congr_ae (it.coeFn_toLp.mono fun z hz => by simp only [Real.inner_apply,x,hz])
    exact integral_congr_ae (jt.coeFn_toLp.mono fun z hz => by simp only [Real.inner_apply,y,hz])
  have d : ⟪x-y,x-y⟫ = 0 := by
    rw [inner_sub_left,show ⟪x,x-y⟫ = ⟪y,x-y⟫ from congrFun eq _,sub_self]
  have r : x = y := sub_eq_zero.mp (inner_self_eq_zero.mp d)
  exact it.coeFn_toLp.symm.trans ((show x =ᵐ[volume] (y : Config n → ℝ) by rw [r]).trans
    jt.coeFn_toLp)


end KacLandau.Hierarchy.Bridge
end
