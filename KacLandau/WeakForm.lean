import KacLandau.Adjoint

/-! # The symmetrized one-particle weak formulation -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

variable {γ : ℝ} {W K : Velocity → ℝ} {P : PDF Velocity}

theorem Mild.inner_int (b : Mild K) (p : Rapid P.val) (v : Velocity) :
    Integrable (fun w => K (v-w)) P.prob := by
  rw [PDF.expect_int]
  exact (b.int' p v).congr (ae_of_all _ fun _ => mul_comm _ _)

theorem Mild.inner (K : Velocity → ℝ) (P : PDF Velocity) (v : Velocity) :
    (∫ w, K (v-w) ∂P.prob) = convolve K P.val v := by
  rw [PDF.expect,convolve_eq]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem Mild.pair (b : Mild K) (p : Rapid P.val) (w : Growth W) :
    Integrable (fun z : Velocity × Velocity => K (z.1-z.2) * W z.1) (P.prob.prod P.prob) := by
  rw [PDF.expect_pair_int]
  exact (b.product_int (p.mul_growth w) p).congr (ae_of_all _ fun _ => by ring)

def weakPair (γ : ℝ) (W : Velocity → ℝ) (z : Velocity × Velocity) :=
  pairOp γ (z.1-z.2) (grad W z.1) (second W z.1)

def symPair (γ : ℝ) (W : Velocity → ℝ) (z : Velocity × Velocity) :=
  weakPair γ W z + weakPair γ W z.swap

namespace Spatial

variable (h : Spatial γ P.val) (a : WeightTest W)
include h a

theorem weak_int :
    Integrable (weakPair γ W) (P.prob.prod P.prob) :=
  (integrable_finsetSum univ (fun i _ => integrable_finsetSum univ
    (fun j _ => (h.ma i j).pair h.rap (a.g₂ i j)))).add
      ((integrable_finsetSum univ (fun i _ => (h.mb i).pair h.rap (a.g₁ i))).const_mul 2)

omit a in
theorem weak_inner (v : Velocity) :
    ∫ w, weakPair γ W (v,w) ∂P.prob = adjoint γ P.val W v := by
  have i (i j) : Integrable (fun w => diffusion γ (v-w) i j * second W v i j) P.prob :=
    ((h.ma i j).inner_int h.rap v).mul_const _
  have j (i) : Integrable (fun w => drift γ (v-w) i * grad W v i) P.prob :=
    ((h.mb i).inner_int h.rap v).mul_const _
  simp only [weakPair,pairOp,contract,dot]
  rw [integral_add (integrable_finsetSum univ fun k _ =>
      integrable_finsetSum univ fun l _ => i k l)
    ((integrable_finsetSum univ fun k _ => j k).const_mul 2),integral_const_mul,
    integral_finsetSum univ (fun k _ => integrable_finsetSum univ fun l _ => i k l),
    integral_finsetSum univ (fun k _ => j k)]
  simp only [integral_finsetSum univ (fun l _ => i _ l),integral_mul_const]
  unfold adjoint contract dot aBar bBar
  simp only [← Mild.inner]

theorem sym_int :
    Integrable (symPair γ W) (P.prob.prod P.prob) :=
  (h.weak_int a).add (h.weak_int a).swap

theorem weak_form :
    (∫ z, symPair γ W z ∂P.prob.prod P.prob) =
      2 * ∫ v, landau γ P.val v * W v := by
  have e : (∫ z, weakPair γ W z ∂P.prob.prod P.prob) = ∫ v, landau γ P.val v * W v := by
    rw [integral_prod _ (h.weak_int a)]
    simp only [h.weak_inner (W := W)]
    rw [P.expect,h.test_integral a]
  unfold symPair
  erw [integral_add (h.weak_int a) (h.weak_int a).swap]
  simp only [Function.comp_apply,integral_prod_swap,e,two_mul]

end Spatial

theorem Reference.weight_deriv {f : Curve} {a : ScalarField} {t : ℝ}
    (h : Reference γ f a) (w : WeightTest W) (p : 0 < t) :
    HasDerivAt (fun s => ∫ v, W v ∂(f s).prob)
      ((∫ z, symPair γ W z ∂(f t).prob.prod (f t).prob) / 2) t := by
  simp only [PDF.expect,(h.spatial p).weak_form w,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [← h.equation _ p]
  exact (h.rap.mul_growth w.g).integral_deriv (h.dt.mul_growth w.g)
    (fun s hs x => (h.deriv _ hs x).mul_const (W x)) p

end KacLandau
end
