import KacLandau.EntropyData
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hilbert representation of a bounded quadratic variational problem

The test family is indexed by the exclusion radius around each collision
diagonal. Its images in the ambient Hilbert space form a subspace, even
when distinct fields agree almost everywhere. The quadratic bound makes
the linear functional independent of this choice of representative.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace KacLandau.Barrier.Entropy

private theorem bounded_scalar {x r C : ℝ} (c : 0 ≤ C) (p : 0 ≤ r)
    (h : ∀ t : ℝ, 2 * (t * x) - (|t| * r)^2 ≤ C) : |x| ≤ √C * r := by
  have e (t : ℝ) := h t
  simp only [mul_pow,sq_abs] at e
  rcases p.eq_or_lt with hr|hr
  · by_cases z : x = 0
    · simp [z,← hr]
    have a := e ((C+1)/x)
    rw [div_mul_cancel₀ _ z,← hr] at a
    linarith
  rw [← Real.sqrt_sq p,← Real.sqrt_mul c]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have u := e (x / r^2)
  field_simp at u
  nlinarith

theorem score_of_variational {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : X → H) (B : X → ℝ) (z : X) (az : A z = 0) (bz : B z = 0)
    (add : ∀ x y : X, ∃ w, A w = A x + A y ∧ B w = B x + B y)
    (smul : ∀ r : ℝ, ∀ x : X, ∃ w, A w = r • A x ∧ B w = r * B x)
    {C : ℝ} (h : ∀ x, 2 * B x - ‖A x‖ ^ 2 ≤ C) :
    ∃ v : H, ‖v‖^2 ≤ C ∧ ∀ x, ⟪v,A x⟫ = B x := by
  have c : 0 ≤ C := by simpa [az,bz] using h z
  have bound (x) : |B x| ≤ √C * ‖A x‖ := by
    apply bounded_scalar c (norm_nonneg _)
    intro r
    obtain ⟨w,p,q⟩ := smul r x
    simpa only [p,q,norm_smul,Real.norm_eq_abs] using h w
  have unique (x y) (e : A x = A y) : B x = B y := by
    obtain ⟨w,p,q⟩ := smul (-1) y
    obtain ⟨b,r,s⟩ := add x w
    have m := bound b
    rw [r,p,e,neg_one_smul,add_neg_cancel,norm_zero,mul_zero,s,q,neg_one_mul,
      ← sub_eq_add_neg,abs_nonpos_iff] at m
    exact sub_eq_zero.mp m
  let S : Submodule ℝ H := {
    carrier := range A
    zero_mem' := ⟨z,az⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      obtain ⟨w,p,_⟩ := add x y
      exact ⟨w,p⟩
    smul_mem' := by
      rintro r _ ⟨x,rfl⟩
      obtain ⟨w,p,_⟩ := smul r x
      exact ⟨w,p⟩ }
  choose g hg using (show ∀ x : S, ∃ y, A y = x.val from fun x => x.property)
  let L : S →ₗ[ℝ] ℝ := {
    toFun := fun x => B (g x)
    map_add' := by
      intro x y
      obtain ⟨w,p,q⟩ := add (g x) (g y)
      refine (unique _ w ?_).trans q
      rw [hg,p,hg,hg]; rfl
    map_smul' := by
      intro r x
      obtain ⟨w,p,q⟩ := smul r (g x)
      refine (unique _ w ?_).trans q
      rw [hg,p,hg]; rfl }
  have l (x : S) : ‖L x‖ ≤ √C * ‖x‖ := by
    have d := bound (g x)
    rw [hg] at d
    exact (Real.norm_eq_abs _).le.trans d
  obtain ⟨D,d,m⟩ := exists_extension_norm_eq S (L.mkContinuous _ l)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm D,?_,fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,m]
    exact (pow_le_pow_left₀ (norm_nonneg _) (L.mkContinuous_norm_le (Real.sqrt_nonneg _) l)
      2).trans_eq (Real.sq_sqrt c)
  rw [← InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  let y : S := ⟨A x,mem_range_self x⟩
  exact (d y).trans (unique (g y) x (hg y))

end KacLandau.Barrier.Entropy
end
