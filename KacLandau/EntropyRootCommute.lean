import KacLandau.EntropyRootApprox

/-!
# Commutation of regularization with the collision rotations

Moving both arguments of the kernel along the same orbit leaves its
value unchanged. Differentiating this identity moves the angular
derivative to the variable in the weak formulation.
-/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {f q : Config n → ℝ} (l : Label n)

def WeakAngular (l : Label n) (f q : Config n → ℝ) :=
  ∀ φ : Config n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, q x * φ x) = -∫ x, f x * tangent l φ x

variable (m : ℕ)

theorem kernel_hit (x y : Config n) (s : ℝ) :
    kernel m (hit l s x - hit l s y) = kernel m (x-y) := by
  have e : hit l s x - hit l s y = hit l s (x-y) :=
    (map_sub (collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 s) x y).symm
  simp only [e,kernel,raw,scale_hit_energy]

theorem kernel_tangent (x y : Config n) :
    fderiv ℝ (kernel m) (x-y) (firstV l x) =
      -tangent l (fun z => kernel m (x-z)) y := by
  have d := ((kernel_smooth m).differentiable one_ne_zero (x-y)).hasFDerivAt
  have a := (hit_deriv l x 0).sub (hit_deriv l y 0)
  have e (z : Config n) : hit l 0 z = z := collide_zero _ _ _ _ _
  have b := ((kernel_smooth m).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 a
  change HasDerivAt (fun s => kernel m (hit l s x - hit l s y))
    (fderiv ℝ (kernel m) (hit l 0 x - hit l 0 y) (firstV l (hit l 0 x) - firstV l (hit l 0 y))) 0 at b
  simp only [e] at b
  have z : (fun s => kernel m (hit l s x - hit l s y)) = fun _ => kernel m (x-y) :=
    funext (kernel_hit l m x y)
  rw [z] at b
  have v := b.unique (hasDerivAt_const 0 (kernel m (x-y)))
  have j := d.comp y ((hasFDerivAt_id (𝕜 := ℝ) (x := y)).const_sub x)
  unfold tangent
  rw [show fderiv ℝ (fun z => kernel m (x-z)) y = _ from j.fderiv]
  simp only [map_sub,comp_apply,neg_apply,id_apply,map_neg,neg_neg] at v ⊢
  exact sub_eq_zero.mp v

theorem commute (i : Integrable f) (w : WeakAngular l f q) (x : Config n) :
    tangent l (mollify m f) x = mollify m q x := by
  have d : ContDiff ℝ 1 (fun z => kernel m (x-z)) :=
    (kernel_smooth m).comp (contDiff_const.sub contDiff_id)
  have k : HasCompactSupport (fun z => kernel m (x-z)) :=
    (kernel_compact m).comp_homeomorph (Homeomorph.subLeft x)
  have r := w _ d k
  unfold tangent mollify
  rw [((kernel_compact m).hasFDerivAt_convolution_right (mul ℝ ℝ)
    i.locallyIntegrable (kernel_smooth m) x).fderiv,
    convolution_precompR_apply _ i.locallyIntegrable ((kernel_compact m).fderiv ℝ)
      ((kernel_smooth m).continuous_fderiv (by decide)),convolution_mul,convolution_mul,r,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [kernel_tangent,mul_neg])

end KacLandau.Barrier.Entropy.Root
end
