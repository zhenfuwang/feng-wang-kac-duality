import KacLandau.EntropyRootCartesian
import KacLandau.AppendixInvariants
import KacLandau.IntegratedSystem

/-!
# Entropy contraction at each discrete collision

The supporting-line proof of Jensen's inequality applies to the
finite mixture, including its holding probability. At a vanishing
density one sends the logarithmic slope to minus infinity.
-/

noncomputable section
open MeasureTheory Filter Set Real Finset
open scoped Topology
namespace KacLandau.Mix

variable {I X : Type*} [Fintype I] [MeasureSpace X] (A : Mix I X) {f g : X → ℝ}

theorem order (h : ∀ x, f x ≤ g x) (x) : A.apply f x ≤ A.apply g x := by
  have e := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left
      (add_le_add (h ((A.edges i).go x)) (h ((A.edges i).back x))) ((A.edges i).bound x).1
  have j := mul_nonneg (sub_nonneg.mpr (A.bound x)) (sub_nonneg.mpr (h x))
  simp only [apply,Jump.delta,mul_sub,sum_sub_distrib,← sum_mul]
  linarith

theorem affine (f : X → ℝ) (a b : ℝ) (x) :
    A.apply (fun y => a * f y + b) x = a * A.apply f x + b := by
  unfold apply
  rw [mul_add,mul_sum,add_right_comm (a * f x)]
  congr 2
  exact sum_congr rfl fun _ _ => by unfold Jump.delta; ring

theorem jensen (h : ∀ x, 0 ≤ f x) (x) :
    A.apply f x * log (A.apply f x) ≤ A.apply (fun y => f y * log (f y)) x := by
  have b (v : ℝ) : (v+1) * A.apply f x + -exp v ≤ A.apply (fun y => f y * log (f y)) x := by
    rw [← A.affine]
    exact A.order (fun y => by linarith [Barrier.tangent_entropy (v := v) (h y)]) x
  have a : 0 ≤ A.apply f x := by
    simpa [apply,Jump.delta] using A.order (f := fun _ => 0) h x
  rcases a.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact le_of_tendsto (f := fun t => -exp t)
      (by simpa using tendsto_exp_atBot.neg)
      (Eventually.of_forall fun t => by simpa [← e] using b t)
  have q := b (log (A.apply f x))
  rw [exp_log e] at q
  linarith

theorem preserve (h : Integrable f) : (∫ x, A.apply f x) = ∫ x, f x := by
  have d := A.dual h (Test.one X)
  rw [A.one] at d
  simpa only [pair,Test.one_apply,mul_one] using d

end KacLandau.Mix

namespace KacLandau.Scheme.Start

variable {n : ℕ} {M γ : ℝ} {P : PDF (Config n)} (a : Start P M)

def iterateLaw (γ : ℝ) (m k : ℕ) : PDF (Config n) where
  val x := M * (collisions γ n).atStep m k a.test x
  meas := measurable_const.mul (Test.meas _)
  nonneg x := mul_nonneg a.pos.le (Test.nonneg _ _)
  int := ((collision_reversible γ n).walk_int a.int m k).const_mul _
  mass := by rw [integral_const_mul,(collision_reversible γ n).mass a.int,a.mass]

theorem iterate_cap (γ : ℝ) (m k : ℕ) (x) : a.iterateLaw γ m k x ≤ M :=
  mul_le_of_le_one_right a.pos.le (Test.le_one _ _)

theorem iterate_step (γ : ℝ) (m k : ℕ) (x) :
    a.iterateLaw γ m (k+1) x = (batch γ m n).apply (a.iterateLaw γ m k).val x := by
  change M * (collisions γ n).atStep m (k+1) a.test x =
    (batch γ m n).apply (fun y => M * (collisions γ n).atStep m k a.test y) x
  simpa only [atStep,Function.iterate_succ_apply',add_zero] using!
    ((batch γ m n).affine ((collisions γ n).atStep m k a.test).val M 0 x).symm

theorem iterate_energy (ip : Integrable energy P.prob) (γ : ℝ) (m k : ℕ) :
    Integrable energy (a.iterateLaw γ m k).prob ∧
    (∫ x, energy x ∂(a.iterateLaw γ m k).prob) = ∫ x, energy x ∂P.prob := by
  simp only [PDF.expect_int,PDF.expect]
  induction k with
  | zero =>
    have e : (fun x => a.iterateLaw γ m 0 x * energy x) =ᵐ[volume]
        fun x => P x * energy x := a.eq.mono fun _ hx => congrArg (· * _) hx.symm
    exact ⟨(P.expect_int.mp ip).congr e.symm,integral_congr_ae e⟩
  | succ k ih =>
    have z : (fun x => a.iterateLaw γ m (k+1) x * energy x) =
        (batch γ m n).apply (fun y => a.iterateLaw γ m k y * energy y) := by
      funext x
      simp only [iterate_step,Mix.apply,Jump.delta,batch,edge,scale_hit_energy,add_mul,sum_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [z]
    exact ⟨(batch γ m n).int ih.1,((batch γ m n).preserve ih.1).trans ih.2⟩

theorem iterate_entropy (ip : Integrable energy P.prob) (hm : 1 ≤ M) (γ : ℝ) (m k : ℕ) :
    (a.iterateLaw γ m k).entropy ≤ P.entropy := by
  have j (r) := (a.iterateLaw γ m r).expect_int.mp ((a.iterateLaw γ m r).log_int hm
    (ae_of_all _ (a.iterate_cap γ m r)) energy_nn (a.iterate_energy ip γ m r).1
      (Barrier.energy_gaussian n))
  induction k with
  | zero =>
    exact (integral_congr_ae (a.eq.mono fun _ hx =>
      congrArg (fun y => y * log y) hx.symm)).le
  | succ k ih =>
    refine le_trans ?_ ih
    unfold PDF.entropy
    refine (integral_mono (j _) ((batch γ m n).int (j k)) (fun x => ?_)).trans_eq
      ((batch γ m n).preserve (j k))
    rw [iterate_step]
    exact (batch γ m n).jensen (a.iterateLaw γ m k).nonneg x

end KacLandau.Scheme.Start
end
