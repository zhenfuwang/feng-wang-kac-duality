import KacLandau.HierarchyDirectSource

/-! # A quantitative gradient estimate for the clipped energy test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}

theorem positive (p : Spatial γ P.val) (x : Velocity) (D : Vec) :
    0 ≤ form (aBar γ P.val x) D D := by
  rw [← (form_integral x p D).2]
  refine integral_nonneg fun w => ?_
  rw [show form (diffusion γ (x-w)) D D = _ from
    diffusion_form (x-w) (WithLp.toLp 2 D) γ]
  exact mul_nonneg (by positivity) (gram_nn _ _)

theorem quadratic {A : Mat} (h : ∀ v, 0 ≤ form A v v) (D E : Vec)
    (g : 0 < δ) (a b : ℝ) :
    let F := fun i => a * D i + b * E i
    form A F F ≤ (1+δ)*a^2*form A D D + (1+δ⁻¹)*b^2*form A E E := by
  let G := fun i => δ * a * D i - b * E i
  let F := fun i => a * D i + b * E i
  have e : δ * ((1+δ)*a^2*form A D D + (1+δ⁻¹)*b^2*form A E E - form A F F) =
      form A G G := by
    simp only [form,contract,KacLandau.outer,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [F,G]
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((h _).trans e.ge) g)

theorem slope_two (k : ℕ) : ContDiff ℝ 2 (slope k) := by
  have p := radius_pos k
  have b : ContDiff ℝ 2 (den k) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt (fun _ => by simp; positivity)
  exact contDiff_id.div b fun x => (zero_lt_one.trans_le (den_ge k x)).ne'

theorem test_two (k : ℕ) (h : ContDiff ℝ 2 φ) : ContDiff ℝ 2 (test k φ) :=
  (cutoff_smooth k).mul ((slope_two k).comp h)

theorem deriv_test (k : ℕ) (h : ContDiff ℝ 2 φ) (i : Fin (n+1)) (x : Config (n+1)) :
    spatialGradient (test k φ) i x = fun j =>
      (cutoff k x * curve k (φ x)) * spatialGradient φ i x j +
        slope k (φ x) * spatialGradient (cutoff k) i x j := by
  funext j
  have d := h.differentiable (by decide)
  have r := (slope_diff k (φ x)).comp_hasFDerivAt x (d x).hasFDerivAt
  unfold spatialGradient test
  erw [dir_mul _ _ ((cutoff_smooth k).differentiable (by decide))
    (((slope_two k).comp h).differentiable (by decide))]
  unfold dir
  erw [r.fderiv]
  simp only [Function.comp_apply,_root_.smul_apply,smul_eq_mul,mul_assoc]

theorem coeff (k : ℕ) (x : Config n) (t : ℝ) :
    cutoff k x * curve k t ∈ Icc (0:ℝ) 1 := by
  have j := den_ge k t
  have q : 0 ≤ curve k t := by unfold curve; positivity
  exact ⟨mul_nonneg (shellCut_nn _ _) q,(mul_le_of_le_one_left q (shellCut_le _ _)).trans
    (div_le_self zero_le_one (one_le_pow₀ j))⟩

theorem test_cost (p : Spatial γ P.val) (h : ContDiff ℝ 2 φ) (g : 0 < δ)
    (k : ℕ) (i : Fin (n+1)) (x : Config (n+1)) :
    cost γ P (test k φ) i x ≤
      (1+δ) * (cutoff k x * curve k (φ x) * cost γ P φ i x) +
      (1+δ⁻¹) * (slope k (φ x)^2 * cost γ P (cutoff k) i x) := by
  unfold cost
  rw [deriv_test k h]
  refine (quadratic (positive p _) _ _ g _ _).trans (add_le_add ?_ (mul_assoc _ _ _).le)
  rw [mul_assoc]
  have l := coeff k x (φ x)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_right l.1 l.2) (positive p _ _)) (by positivity)

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
