import KacLandau.JointFisherTensor
import KacLandau.Variance

/-! # Centering and second moments of tensorized directional scores -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace InitialScore
open MaxwellMolecules JointFisher
variable {γ : ℝ} {R : PDF Velocity} {p : Velocity → KacLandau.Vec}
    (h : InitialScore γ R p)

open Finset

theorem sum_sq {g : Velocity → ℝ} (i : Integrable g R.prob)
    (q : Integrable (fun x => g x ^ 2) R.prob) (z : (∫ v, g v ∂R.prob) = 0)
    (n : ℕ) :
    (∫ x : Config n, (∑ j, g (x j))^2 ∂law n R.prob) = n * ∫ v, g v ^ 2 ∂R.prob := by
  have b (j : Fin n) : Integrable (fun x : Config n => g (x j)) (law n R.prob) :=
    (mp_eval R.prob j).integrable_comp_of_integrable i
  have c (j : Fin n) : Integrable (fun x : Config n => g (x j)^2) (law n R.prob) :=
    (mp_eval R.prob j).integrable_comp_of_integrable q
  have a (j k : Fin n) : Integrable (fun x : Config n => g (x j)*g (x k)) (law n R.prob) :=
    integrable_mul_sq (b j).1 (b k).1 (c j) (c k)
  have e (j : Fin n) : (∑ k, ∫ x : Config n, g (x j) * g (x k) ∂law n R.prob) =
      ∫ v, g v ^ 2 ∂R.prob := by
    rw [sum_eq_single j]
    · simp_rw [← sq]
      exact mp_int (mp_eval R.prob j) q
    · intro k _ ne
      rw [independent_mul (mp_pair R.prob ne.symm) i i,z,zero_mul]
    simp
  have u (x : Config n) : (∑ j, g (x j))^2 = ∑ j, ∑ k, g (x j) * g (x k) := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [u]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => a j k))]
  simp_rw [integral_finsetSum _ (fun k _ => a _ k),e]
  simp

include h
theorem score_zero (a : Axis) : (∫ v, p v a ∂R.prob) = 0 := by
  rw [PDF.expect]
  have b := clip_integral (h.int_partial a)
  have d := (dx_clip_integral R.int a).neg
  refine tendsto_nhds_unique (b.congr (fun k => ?_)) (by simpa using d)
  rw [h.weak a _ (clip_smooth k) (clip_support k),neg_neg]

theorem directional (u : Velocity) :
    Integrable (fun v => dot (p v) u.ofLp) R.prob ∧
    Integrable (fun v => dot (p v) u.ofLp ^ 2) R.prob ∧
    (∫ v, dot (p v) u.ofLp ∂R.prob) = 0 := by
  have m (a : Axis) : Integrable (fun v => p v a) R.prob := R.expect_int.mpr (h.int_partial _)
  have j : Integrable (fun v => dot (p v) u.ofLp) R.prob :=
    integrable_finsetSum _ fun a _ => (m a).mul_const _
  refine ⟨j,?_,?_⟩
  · refine (h.score_sq_int.mul_const (vecSq u.ofLp)).mono_nonneg
      (j.1.pow 2) (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun v => ?_)
    exact Finset.sum_mul_sq_le_sq_mul_sq _ (p v) u.ofLp
  unfold dot
  rw [integral_finsetSum _ (fun a _ => (m a).mul_const _)]
  simp [integral_mul_const,h.score_zero]

end InitialScore

end KacLandau
end
