import KacLandau.JointFisherPropagation

/-! # One-coordinate weak integration by parts on slices of a tensor product -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace InitialScore
open MaxwellMolecules JointFisher
variable {γ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}
    (h : InitialScore γ R p)

include h in
theorem slice (i : Fin (n+1)) (a : Axis) (x : Config n)
    {φ : Config (n+1) → ℝ} (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i).symm
    (∫ v, fderiv ℝ φ (e (v,x)) (unit (i,a)) ∂R.prob) =
      -∫ v, p (e (v,x) i) a * φ (e (v,x)) ∂R.prob := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i).symm
  let K := ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Velocity) i
  let g (v : Velocity) := e (v,x)
  have u (v : Velocity) : g v i = v := Fin.insertNth_apply_same (α := fun _ => Velocity) i v x
  have z (v : Velocity) (j : Fin n) : g v (i.succAbove j) = x j :=
    Fin.insertNth_apply_succAbove (α := fun _ => Velocity) i v x j
  have E : g = fun v => K v + g 0 := by
    funext v
    apply funext
    refine i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩
    · simp [K,u]
    simp [K,z,Fin.succAbove_ne]
  have b (v : Velocity) : HasFDerivAt g K v := by
    rw [E]
    exact K.hasFDerivAt.add_const _
  have r : ContDiff ℝ 1 (φ ∘ g) := d.comp (by rw [E]; exact K.contDiff.add contDiff_const)
  have s : HasCompactSupport (φ ∘ g) := by
    refine HasCompactSupport.intro (k.image (continuous_apply i)) fun v hv =>
      image_eq_zero_of_notMem_tsupport (f := φ) (fun j => hv ⟨g v,j,u v⟩)
  have j (v : Velocity) : dx a (φ ∘ g) v = fderiv ℝ φ (g v) (unit (i,a)) := by
    unfold dx dir
    rw [((d.differentiable (by decide) (g v)).hasFDerivAt.comp v (b v)).fderiv]
    rfl
  change (∫ v, fderiv ℝ φ (g v) (unit (i,a)) ∂R.prob) = -∫ v, p (g v i) a * φ (g v) ∂R.prob
  rw [PDF.expect,PDF.expect]
  simpa only [j,u,Function.comp_apply,mul_assoc] using h.weak a (φ ∘ g) r s

end InitialScore

end KacLandau
end
