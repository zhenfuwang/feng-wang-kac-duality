import KacLandau.Jump

/-! # One explicit Markov step built from finitely many jumps -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X I : Type*} [MeasureSpace X] [Fintype I]

structure Mix (I X : Type*) [Fintype I] [MeasureSpace X] where
  edges : I → Jump X
  bound : ∀ x, 2 * ∑ i, (edges i).rate x ≤ 1

namespace Mix

variable (A : Mix I X)

def apply (f : X → ℝ) (x : X) := f x + ∑ i, (A.edges i).delta f x

theorem bound_apply (v : Test X) (x : X) : A.apply v.val x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · have h := sum_le_sum (s := univ) fun i _ => (A.edges i).low v x
    rw [sum_neg_distrib,← sum_mul,← mul_sum] at h
    unfold apply
    linarith [mul_le_mul_of_nonneg_right (A.bound x) (v.nonneg x)]
  · have h := sum_le_sum (s := univ) fun i _ => (A.edges i).high v x
    rw [← sum_mul,← mul_sum] at h
    unfold apply
    linarith [mul_le_mul_of_nonneg_right (A.bound x) (sub_nonneg.mpr (v.le_one x))]

def move (v : Test X) : Test X where
  val := A.apply v.val
  meas := v.meas.add (Finset.measurable_fun_sum _ fun i _ => (A.edges i).measurable v.meas)
  bound := A.bound_apply v

theorem int {f : X → ℝ} (i : Integrable f) : Integrable (A.apply f) :=
  i.add (integrable_finsetSum _ fun j _ => (A.edges j).int i)

theorem dual {f : X → ℝ} (i : Integrable f) (w : Test X) :
    pair (A.apply f) w = pair f (A.move w) := by
  have a (j) := w.mul ((A.edges j).int i)
  have b (j) := (A.edges j).int_right i w
  change (∫ x, A.apply f x * w x) = ∫ x, f x * A.apply w.val x
  simp only [apply,add_mul,sum_mul,mul_add,mul_sum]
  rw [integral_add (w.mul i) (integrable_finsetSum _ (fun j _ => a j)),
    integral_add (w.mul i) (integrable_finsetSum _ (fun j _ => b j)),
    integral_finsetSum _ (fun j _ => a j),integral_finsetSum _ (fun j _ => b j)]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => (A.edges j).rev i w)

theorem fixed (w : Test X) (g : ∀ i x, w ((A.edges i).go x) = w x)
    (b : ∀ i x, w ((A.edges i).back x) = w x) : A.move w = w := by
  apply Test.ext
  intro x
  change A.apply w.val x = w x
  simp [apply,Jump.delta,g,b,← two_mul]

theorem one : A.move (Test.one X) = Test.one X :=
  A.fixed _ (fun _ _ => rfl) (fun _ _ => rfl)

def scheme (g : Grid) (e : ℕ → Mix I X) : Scheme X where
  toGrid := g
  move m := (e m).move

theorem reversible (g : Grid) (e : ℕ → Mix I X) : (scheme g e).Reversible :=
  ⟨fun m _ i => (e m).int i,fun m _ w i => (e m).dual i w,fun m => (e m).one⟩

theorem valid (g : Grid) (e : ℕ → Mix I X) {f d : X → ℝ}
    (i : Integrable f) (j : Integrable d)
    (approx : Tendsto (fun m => lOne ((g.step m)⁻¹ • ((e m).apply f - f) - d))
      atTop (𝓝 0)) : (scheme g e).Valid f d := by
  refine ⟨i,j,fun ε he => ?_⟩
  filter_upwards [approx.eventually (gt_mem_nhds he)] with m hm
  intro v
  change |pair f ((e m).move v) - pair f v - g.step m * pair d v| ≤ g.step m * ε
  have k := (e m).int i
  have z := (pair_diff ((k.sub i).smul (g.step m)⁻¹) j v).trans hm.le
  rw [pair_mul,pair_sub k i,(e m).dual i,inv_mul_eq_div,div_sub' (g.pos m).ne',abs_div,
    abs_of_pos (g.pos m),div_le_iff₀ (g.pos m),mul_comm ε] at z
  exact z

end Mix
end KacLandau
end
