import KacLandau.JointFisherRotation

/-! # The Fisher bound is preserved at every finite Maxwell step -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open Finset

theorem edge_pair (m : ℕ) (l : Label n) (v : Field n) (w : Test (Config n)) :
    pair ((edge 0 m l).delta (integrand v)) w =
      (reserve n * radius m) * (pair (integrand (rotate v l (radius m))) w +
        pair (integrand (rotate v l (-radius m))) w - 2 * pair (integrand v) w) := by
  let f := integrand (rotate v l (radius m))
  let g := integrand (rotate v l (-radius m))
  have i : Integrable f := integrand_int _
  have j : Integrable g := integrand_int _
  have e : (edge 0 m l).delta (integrand v) =
      (reserve n * radius m) • (f + g - (2:ℝ) • integrand v) := by
    funext x
    simp only [edge,Jump.delta,weight_zero,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,
      f,g,integrand_rotate]
  rw [e,pair_mul,pair_sub (i.add j) ((integrand_int v).smul (2:ℝ)),pair_mul]
  have r : pair (f+g) w = pair f w + pair g w := by
    simp only [pair,Pi.add_apply,add_mul,integral_add (w.mul i) (w.mul j)]
  rw [r]

theorem step_pair (m : ℕ) (v : Field n) (w : Test (Config n)) :
    pair (integrand v) ((collisions 0 n).move m w) =
      pair (integrand v) w +
        ∑ l : Label n, (reserve n * radius m) *
          (pair (integrand (rotate v l (radius m))) w +
            pair (integrand (rotate v l (-radius m))) w - 2 * pair (integrand v) w) := by
  change pair (integrand v) ((batch 0 m n).move w) = _
  rw [← (batch 0 m n).dual (integrand_int v)]
  have d (l : Label n) (_ : l ∈ Finset.univ) :=
    w.mul ((edge 0 m l).int (integrand_int v))
  simp only [pair,Mix.apply,add_mul,sum_mul,batch]
  rw [integral_add (w.mul (integrand_int v)) (integrable_finsetSum _ d),
    integral_finsetSum _ d]
  exact congrArg (_ + ·) (sum_congr rfl fun l _ => edge_pair m l v w)

theorem step_le (m : ℕ) {C : ℝ} {w : Test (Config n)}
    (h : ∀ v : Field n, pair (integrand v) w ≤ C) (v : Field n) :
    pair (integrand v) ((collisions 0 n).move m w) ≤ C := by
  rw [step_pair]
  let b := pair (integrand v) w
  have k : 0 ≤ reserve n * radius m := mul_nonneg (reserve_pos _).le (radius_pos _).le
  have q := mul_le_mul_of_nonneg_right (batch_bound m n) (sub_nonneg.mpr (h v))
  refine le_trans (add_le_add le_rfl (sum_le_sum (s := univ) (fun l _ =>
    mul_le_mul_of_nonneg_left
      (show pair (integrand (rotate v l (radius m))) w +
        pair (integrand (rotate v l (-radius m))) w - 2*b ≤ 2*(C-b) by
        linarith only [h (rotate v l (radius m)),h (rotate v l (-radius m))]) k))) ?_
  rw [← sum_mul]
  unfold b
  linarith only [q]

end JointFisher

end KacLandau
end
