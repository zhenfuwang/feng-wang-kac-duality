import KacLandau.EntropyWeakField

/-!
# A weak angular logarithmic derivative without positivity assumptions

Each component of the score includes the square root of the angular
collision rate. Its distributional characterization tests against compact
fields off the corresponding collision diagonal. The ambient L² space is
taken with respect to the full probability law, including its zero set.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy

variable {n k j : ℕ} {χ : ℝ → ℝ} {γ C : ℝ} {g : PDF (Config n)}

namespace Field

variable (γ : ℝ) (c : Cut χ) (g : PDF (Config n)) (u : Field n k) (v : Field n j)

theorem vector_join : (u.join v).vector γ c g = u.vector γ c g + v.vector γ c g := by
  ext1 l
  rw [PiLp.add_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((u.test_mem γ c g l).toLp _) ((v.test_mem γ c g l).toLp _),
    ((u.join v).test_mem γ c g l).coeFn_toLp,(u.test_mem γ c g l).coeFn_toLp,
    (v.test_mem γ c g l).coeFn_toLp] with x ha hb hc hd
  exact hb.trans ((show (u.join v).test γ l x = _ from mul_add _ _ _).trans
    ((congrArg₂ (· + ·) hc hd).symm.trans ha.symm))

theorem vector_scale (r : ℝ) : (u.scale r).vector γ c g = r • u.vector γ c g := by
  ext1 l
  rw [PiLp.smul_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r ((u.test_mem γ c g l).toLp _),
    ((u.scale r).test_mem γ c g l).coeFn_toLp,(u.test_mem γ c g l).coeFn_toLp] with x ha hb hc
  exact hb.trans ((show (u.scale r).test γ l x = r * u.test γ l x from mul_left_comm _ _ _).trans
    ((congrArg (r * ·) hc).symm.trans ha.symm))

include c in
theorem linear_join : (u.join v).linear γ g = u.linear γ g + v.linear γ g := by
  simp only [linear,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_add (u.source_int γ c g l) (v.source_int γ c g l)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [source,join,tangent,fderiv_fun_add ((u.smooth l).differentiable one_ne_zero x)
    ((v.smooth l).differentiable one_ne_zero x),_root_.add_apply]
  ring

theorem linear_scale (r : ℝ) : (u.scale r).linear γ g = r * u.linear γ g := by
  simp only [linear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [source,scale,tangent,fderiv_const_mul ((u.smooth l).differentiable one_ne_zero x),
    _root_.smul_apply,smul_eq_mul]
  ring

end Field

/-- Distributional angular derivative in the weighted probability space.
The test factor on the left is the square root of the rate times the
field, while the right side is minus the integral of its angular derivative
times the full rate. -/
def WeakScore (γ : ℝ) (g : PDF (Config n)) (v : ScoreSpace g) : Prop :=
  ∀ k (u : Field n k), (∑ l, ∫ x, v.ofLp l x * u.test γ l x ∂g.prob) = u.linear γ g

theorem weakScore_iff (c : Cut χ) (v : ScoreSpace g) :
    WeakScore γ g v ↔ ∀ k (u : Field n k), ⟪v,u.vector γ c g⟫ = u.linear γ g := by
  have a (k) (u : Field n k) : ⟪v,u.vector γ c g⟫ =
      ∑ l, ∫ x, v.ofLp l x * u.test γ l x ∂g.prob := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ((u.test_mem γ c g l).coeFn_toLp.mono fun x hx => ?_)
    change ⟪v.ofLp l x,(u.test_mem γ c g l).toLp _ x⟫ = _
    simp only [Real.inner_apply,hx]
  simp only [a,WeakScore]

theorem weakScore_exists (c : Cut χ)
    (b : ∀ k (u : Field n k), (∫ x, u.cost γ x ∂g.prob) ≤ C) :
    ∃ v : ScoreSpace g, ‖v‖^2 ≤ C ∧ WeakScore γ g v := by
  let A (u : Σ k, Field n k) := u.2.vector γ c g
  let B (u : Σ k, Field n k) := u.2.linear γ g
  let z : Σ k, Field n k := ⟨0,(Field.empty n).scale 0⟩
  have az : A z = 0 := by simp [A,z,Field.vector_scale]
  have bz : B z = 0 := by simp [B,z,Field.linear_scale]
  have y : ∃ v : ScoreSpace g, ‖v‖^2 ≤ C ∧ ∀ u, ⟪v,A u⟫ = B u := by
    refine score_of_variational A B z az bz (fun x y => ?_) (fun r x => ?_) (fun x => ?_)
    · exact ⟨⟨_,x.2.join y.2⟩,Field.vector_join γ c g _ _,Field.linear_join γ c g _ _⟩
    · exact ⟨⟨_,x.2.scale r⟩,Field.vector_scale γ c g _ _,Field.linear_scale γ g _ _⟩
    exact (x.2.cost_eq γ c g).symm.le.trans (b _ _)
  obtain ⟨v,p,q⟩ := y
  exact ⟨v,p,(weakScore_iff c v).mpr fun k u => q ⟨k,u⟩⟩

theorem WeakScore.bound {v : ScoreSpace g} (h : WeakScore γ g v) (c : Cut χ) (u : Field n k) :
    (∫ x, u.cost γ x ∂g.prob) ≤ ‖v‖^2 := by
  rw [u.cost_eq γ c g,← (weakScore_iff c v).mp h k u]
  nlinarith [real_inner_le_norm v (u.vector γ c g),sq_nonneg (‖v‖ - ‖u.vector γ c g‖)]

end KacLandau.Barrier.Entropy
end
