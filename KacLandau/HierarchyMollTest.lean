import KacLandau.HierarchyMollFlux

/-! # Testing the distributional equation with translated kernels -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root

variable {n : ℕ} {ι : Type} [Fintype ι]
    {u G : Config n → ℝ} {A : ι → ι → Config n → ℝ} {F : ι → Config n → ℝ}

def translate (m : ℕ) (x y : Config n) := kernel m (x-y)

theorem translate_two (m : ℕ) (x : Config n) : ContDiff ℝ 2 (translate m x) :=
  (kernel_two m).comp (contDiff_const.sub contDiff_id)

theorem translate_compact (m : ℕ) (x : Config n) : HasCompactSupport (translate m x) :=
  (kernel_compact m).comp_homeomorph (Homeomorph.subLeft x)

theorem translate_dir (m : ℕ) (x y v : Config n) :
    dir v (translate m x) y = -dir v (kernel m) (x-y) := by
  have d (z) : HasFDerivAt (fun a => x-a) (-(ContinuousLinearMap.id ℝ (Config n))) z :=
    (hasFDerivAt_id z).const_sub x
  unfold translate
  rw [dir_comp v y _ d ((kernel_smooth m).differentiable one_ne_zero)]
  simp [dir]

theorem translate_dd (m : ℕ) (x y v w : Config n) :
    dd v w (translate m x) y = dir v (dir w (kernel m)) (x-y) := by
  have d (z) : HasFDerivAt (fun a => x-a) (-(ContinuousLinearMap.id ℝ (Config n))) z :=
    (hasFDerivAt_id z).const_sub x
  have c : ContDiff ℝ 2 (fun z => x-z) := contDiff_const.sub contDiff_id
  unfold translate
  rw [dd_comp v w y _ d c (kernel_two m),dir_dir _ _ _ (kernel_two m)]
  simp [dd]

def action (e : ι → Config n) (A : ι → ι → Config n → ℝ) (F : ι → Config n → ℝ)
    (G u ψ : Config n → ℝ) :=
  (∫ y, G y * ψ y) - ∑ i,
    ((∑ j, ∫ y, A i j y * u y * dd (e i) (e j) ψ y) + ∫ y, F i y * dir (e i) ψ y)

theorem dir_flux (e : ι → Config n) (m : ℕ)
    (a : ∀ i j, Integrable (fun y => A i j y * u y)) (f : ∀ i, Integrable (F i))
    (i : ι) (x : Config n) :
    dir (e i) (flux e m A F u i) x =
      (∑ j, dir (e i) (dir (e j) (mollify m (fun y => A i j y * u y))) x) -
        dir (e i) (mollify m (F i)) x := by
  let B (j : ι) := dir (e j) (mollify m (fun y => A i j y * u y))
  have h (j : ι) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (B j) x :=
    (dir_d _ (moll_two m (a i j))).differentiable one_ne_zero x
  change dir (e i) (fun z => (∑ j, B j z) - mollify m (F i) z) x =
    (∑ j, dir (e i) (B j) x) - dir (e i) (mollify m (F i)) x
  have d : DifferentiableAt ℝ (fun z => ∑ j, B j z) x := DifferentiableAt.fun_sum h
  unfold dir
  rw [fderiv_fun_sub d ((smooth m (f i)).differentiable one_ne_zero x),fderiv_fun_sum h,
    _root_.sub_apply,_root_.sum_apply]

theorem rhs_eq (e : ι → Config n) (m : ℕ)
    (a : ∀ i j, Integrable (fun y => A i j y * u y)) (f : ∀ i, Integrable (F i))
    (G : Config n → ℝ) (x : Config n) :
    rhs e m A F G u x =
      mollify m G x - ∑ i, ((∑ j, ((fun y => A i j y * u y) ⋆[ContinuousLinearMap.mul ℝ ℝ]
        dir (e i) (dir (e j) (kernel m))) x) -
        (F i ⋆[ContinuousLinearMap.mul ℝ ℝ] dir (e i) (kernel m)) x) := by
  simp only [rhs,source,dir_flux e m a f,conv_twice _ _ _ (a _ _)]
  simp only [mollify,conv_deriv _ (f _) (kernel_smooth m) (kernel_compact m)]

theorem rhs_test (e : ι → Config n) (m : ℕ)
    (a : ∀ i j, Integrable (fun y => A i j y * u y)) (f : ∀ i, Integrable (F i))
    (G : Config n → ℝ) (x : Config n) :
    rhs e m A F G u x = action e A F G u (translate m x) := by
  rw [rhs_eq e m a f]
  simp only [action,translate_dd,translate_dir,mul_neg,integral_neg,sub_eq_add_neg,
    convolution_mul,mollify]
  rfl

end KacLandau.Hierarchy.Bridge.Moll
end
