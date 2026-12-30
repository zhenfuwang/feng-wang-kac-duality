import KacLandau.ParabolicDerivative

/-! # Differentiating the heat convolution in space -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {g : Config n → E} {A B : ℝ}

def spread (f : Config n → ℝ) (g : Config n → E) (x : Config n) :=
  ∫ y, f y • g (x-y)

theorem spread_int (i : Integrable f) (c : Continuous g)
    (b : ∀ y, ‖g y‖ ≤ B) (x : Config n) :
    Integrable (fun y => f y • g (x-y)) :=
  (i.norm.mul_const B).mono'
    (i.1.smul (c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))

theorem spread_cont (i : Integrable f) (c : Continuous g) (b : ∀ y, ‖g y‖ ≤ B) :
    Continuous (spread f g) := by
  refine continuous_of_dominated (fun x => (spread_int i c b x).1)
    (fun x => ae_of_all _ fun y => ?_) (i.norm.mul_const B)
    (ae_of_all _ fun y => continuous_const.smul (c.comp (continuous_id.sub continuous_const)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)

theorem spread_deriv (i : Integrable f) (c : ContDiff ℝ 1 g)
    (a : ∀ y, ‖g y‖ ≤ A) (b : ∀ y, ‖fderiv ℝ g y‖ ≤ B) (x : Config n) :
    HasFDerivAt (spread f g) (spread f (fderiv ℝ g) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => f y • g (z-y)) (F' := fun z y => f y • fderiv ℝ g (z-y))
    (univ_mem : univ ∈ 𝓝 x) (Eventually.of_forall fun z => (spread_int i c.continuous a z).1)
    (spread_int i c.continuous a x)
    (spread_int i (c.continuous_fderiv (by decide)) b x).1
    (ae_of_all _ fun y z _ => ?_) (i.norm.mul_const B) (ae_of_all _ fun y z _ => ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)
  have y' := (c.differentiable one_ne_zero (z-y)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)
  exact y'.const_smul (f y)

theorem spread_smooth (i : Integrable f) (c : ContDiff ℝ 1 g)
    (a : ∀ y, ‖g y‖ ≤ A) (b : ∀ y, ‖fderiv ℝ g y‖ ≤ B) :
    ContDiff ℝ 1 (spread f g) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (spread_deriv i c a b x).differentiableAt,?_⟩
  rw [show fderiv ℝ (spread f g) = spread f (fderiv ℝ g) from
    funext fun x => (spread_deriv i c a b x).fderiv]
  exact spread_cont i (c.continuous_fderiv (by decide)) b

end

theorem as_spread (p : 0 < d) (f : Config n → ℝ) : heat d f = spread f (K d) :=
  funext (convolution p f)

theorem first (p : 0 < d) (i : Integrable f) :
    fderiv ℝ (heat d f) = spread f (fderiv ℝ (K d)) := by
  rw [as_spread p]
  exact funext fun x => (spread_deriv i ((K_smooth d).of_le (by decide))
    (K_le p) (K_deriv_bound p) x).fderiv

theorem smooth (p : 0 < d) (i : Integrable f) : ContDiff ℝ 2 (heat d f) := by
  refine (contDiff_succ_iff_fderiv (n := 1)).mpr ⟨?_,by simp,?_⟩
  · rw [as_spread p]
    exact fun x => (spread_deriv i ((K_smooth d).of_le (by decide))
      (K_le p) (K_deriv_bound p) x).differentiableAt
  rw [first p i]
  exact spread_smooth i ((K_smooth d).fderiv_right (by norm_num))
    (K_deriv_bound p) (K_second_bound p)

theorem second (p : 0 < d) (i : Integrable f) (x : Config n) :
    fderiv ℝ (fderiv ℝ (heat d f)) x = spread f (fderiv ℝ (fderiv ℝ (K d))) x := by
  rw [first p i]
  exact (spread_deriv i ((K_smooth d).fderiv_right (by norm_num))
    (K_deriv_bound p) (K_second_bound p) x).fderiv

theorem lap_repr (p : 0 < d) (i : Integrable f) (x : Config n) :
    laplacian (heat d f) x = ∫ y, f y * laplacian (K d) (x-y) := by
  let J := fderiv ℝ (fderiv ℝ (K d : Config n → ℝ))
  have z := spread_int i (g := J)
    (((K_smooth d).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide))
    (K_second_bound p) x
  have k (v : Config n) := z.apply_continuousLinearMap v
  have h (v : Config n) : Integrable (fun y => f y * J (x-y) v v) := (k v).apply_continuousLinearMap v
  have e (v : Config n) : spread f J x v v = ∫ y, f y * J (x-y) v v := by
    rw [spread,integral_apply z,integral_apply (z.apply_continuousLinearMap v)]
    rfl
  simp only [laplacian,second p i,Finset.mul_sum]
  change (∑ j, ∑ a, spread f J x (Pi.single j (basis a)) (Pi.single j (basis a))) = _
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => h _)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_finsetSum _ (fun _ _ => h _)]
    exact Finset.sum_congr rfl fun _ _ => e _

end KacLandau.Barrier.Heat
end
