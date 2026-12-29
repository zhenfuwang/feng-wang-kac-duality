import KacLandau.HierarchyPatchFrame

/-! # Solving the moving normal equations

On any positive cylinder the Gram matrix is absolutely continuous.
For nonsingular spatial systems the scalar traces thus determine
absolutely continuous coefficients without time regularity of the
underlying field.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
namespace KacLandau.Hierarchy.Bridge

variable {γ δ T : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}

theorem ac_prod {ι : Type*} (s : Finset ι) (w : ι → ℝ → ℝ)
    (c : ∀ i, AbsolutelyContinuousOnInterval (w i) δ T) :
    AbsolutelyContinuousOnInterval (fun t => ∏ i ∈ s, w i t) δ T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const.absolutelyContinuousOnInterval
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (c i).fun_mul ih

theorem ac_inv {g : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval g δ T)
    (k : ∀ t ∈ uIcc δ T, g t ≠ 0) :
    AbsolutelyContinuousOnInterval (fun t => (g t)⁻¹) δ T := by
  obtain ⟨C,c⟩ := isCompact_uIcc.exists_bound_of_continuousOn (h.continuousOn.inv₀ k)
  have j : LipschitzOnWith ⟨C^2,sq_nonneg _⟩ (fun x : ℝ => x⁻¹) (g '' uIcc δ T) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change ‖(g x)⁻¹ - (g y)⁻¹‖ ≤ C^2 * ‖g x - g y‖
    rw [inv_sub_inv' (k x hx) (k y hy),norm_mul,norm_mul,norm_sub_rev]
    have cp : 0 ≤ C := (norm_nonneg _).trans (c x hx)
    calc
      _ ≤ C * ‖g x - g y‖ * C := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (c x hx) (norm_nonneg _))
          (c y hy) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact j.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h

theorem ac_det {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (c : ∀ i j, AbsolutelyContinuousOnInterval (fun t => G t i j) δ T) :
    AbsolutelyContinuousOnInterval (fun t => (G t).det) δ T := by
  simp only [Matrix.det_apply']
  refine ac_sum _ (fun σ t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G t (σ i) i) ?_
  intro σ
  exact contDiffOn_const.absolutelyContinuousOnInterval.fun_mul
    (ac_prod _ (fun i t => G t (σ i) i) fun i => c _ _)

namespace Frame
variable (F : Frame γ δ T f a v n m)

def coeff (i : Fin m) (t : ℝ) := ((F.gram t)⁻¹).mulVec (fun j => F.Y j t) i

theorem projection (h : Regular f a) (k : ∀ t ∈ Icc δ T, (F.gram t).det ≠ 0) :
    F.Projection F.coeff := by
  have c (i j) : AbsolutelyContinuousOnInterval (fun t => F.gram t i j) δ T :=
    (F.u i).gram_ac (F.u j) h F.positive F.lt
  have d := ac_inv (ac_det c) (by rwa [uIcc_of_le F.lt.le])
  have inv (i j) : AbsolutelyContinuousOnInterval (fun t => (F.gram t)⁻¹ i j) δ T := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
      Matrix.adjugate_apply]
    refine d.fun_mul (ac_det (G := fun t => (F.gram t).updateRow j (Pi.single i 1)) ?_)
    intro r s
    by_cases e : r = j
    · simp only [Matrix.updateRow_apply,e,↓reduceIte]
      exact contDiffOn_const.absolutelyContinuousOnInterval
    · simp only [Matrix.updateRow_apply,e,↓reduceIte]
      exact c _ _
  constructor
  · intro i
    change AbsolutelyContinuousOnInterval (fun t => F.coeff i t) δ T
    simp only [coeff,Matrix.mulVec,dotProduct]
    exact ac_sum Finset.univ (fun j t => (F.gram t)⁻¹ i j * F.Y j t)
      fun j => (inv i j).fun_mul (F.trace j).regular.1
  intro t ht i
  have w : (F.gram t).mulVec (fun j => F.coeff j t) = (fun j => F.Y j t) := by
    unfold coeff
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (k t ht)),
      Matrix.one_mulVec]
  rw [← show (F.gram t).mulVec (fun j => F.coeff j t) i = F.Y i t from congrFun w i]
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Frame
end KacLandau.Hierarchy.Bridge
end
