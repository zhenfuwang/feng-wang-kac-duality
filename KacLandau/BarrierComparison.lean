import KacLandau.BarrierMaximum

/-! # Comparison and uniqueness for the regularized classical equation -/

noncomputable section
open Set Finset
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t B : ℝ} {χ : ℝ → ℝ} {F G : ℝ → Config n → ℝ}

theorem regularized_sub (γ ε : ℝ) (χ : ℝ → ℝ) {φ ψ : Config n → ℝ}
    (d : ContDiff ℝ 2 φ) (e : ContDiff ℝ 2 ψ) (x : Config n) :
    regularized γ ε χ n (φ - ψ) x = regularized γ ε χ n φ x - regularized γ ε χ n ψ x := by
  have k : fderiv ℝ (φ - ψ) = fderiv ℝ φ - fderiv ℝ ψ := by
    funext y
    exact fderiv_sub (d.differentiable (by decide) y) (e.differentiable (by decide) y)
  have a := (d.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  have b := (e.fderiv_right (m := 1) (by norm_num)).differentiable (by decide) x
  have f : ContDiff ℝ 2 (φ - ψ) := d.sub e
  simp only [regularized_angular _ _ _ f,regularized_angular _ _ _ d,
    regularized_angular _ _ _ e,angular_eq _ _ _ f,angular_eq _ _ _ d,
    angular_eq _ _ _ e,curvature,laplacian,k,fderiv_sub a b,_root_.sub_apply,
    Pi.sub_apply,sub_add_sub_comm,mul_sub,sub_div,sum_sub_distrib]

theorem ClassicalSolution.sub (a : ClassicalSolution γ ε χ T F) (b : ClassicalSolution γ ε χ T G) :
    ClassicalSolution γ ε χ T (F - G) := by
  refine ⟨a.cont.sub b.cont,?_,fun s hs => (a.smooth s hs).sub (b.smooth s hs),?_⟩
  · obtain ⟨M,h⟩ := a.bounded
    obtain ⟨N,k⟩ := b.bounded
    exact ⟨M+N,fun s hs y => (abs_sub _ _).trans (add_le_add (h s hs y) (k s hs y))⟩
  intro s hs y
  rw [Pi.sub_apply,regularized_sub _ _ _ (a.smooth s hs) (b.smooth s hs)]
  exact (a.equation s hs y).sub (b.equation s hs y)

theorem ClassicalSolution.comparison (a : ClassicalSolution γ ε χ T F)
    (b : ClassicalSolution γ ε χ T G) (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r)
    (init : ∀ x, F 0 x ≤ G 0 x) (ht : t ∈ Icc 0 T) (x : Config n) :
    F t x ≤ G t x := by
  have p : ∀ x, 0 ≤ (G - F) 0 x := fun y => sub_nonneg.mpr (init y)
  exact sub_nonneg.mp ((b.sub a).nonneg hε hχ p ht x)

theorem ClassicalSolution.unique (a : ClassicalSolution γ ε χ T F)
    (b : ClassicalSolution γ ε χ T G) (hε : 0 ≤ ε) (hχ : ∀ r, 0 ≤ χ r)
    (init : F 0 = G 0) : EqOn F G (Icc 0 T) := by
  intro t ht
  funext x
  exact le_antisymm (a.comparison b hε hχ (fun y => (congrFun init y).le) ht x)
    (b.comparison a hε hχ (fun y => (congrFun init.symm y).le) ht x)

end KacLandau.Barrier
end
