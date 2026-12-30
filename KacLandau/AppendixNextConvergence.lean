import KacLandau.AppendixNextDissipation
import KacLandau.AppendixConstruction

/-!
# Convergence along the entire viscosity sequence in Appendix A

The conserved energy cutoffs of the limit provide uniform tightness.
Consequently the estimates for integrable tests extend to bounded
measurable tests, without any moment assumptions on the initial density.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau
open Barrier Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {γ T M B : ℝ} {χ : ℝ → ℝ}
  {P : ℕ → PDF (Config n)} {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}
  {P₀ : PDF (Config n)} {φ : Config n → ℝ}

private theorem truncate_bound (Q : PDF (Config n)) (k : ℕ)
    (d : Measurable φ) (b : ∀ x, |φ x| ≤ B) :
    dist (∫ x, φ x ∂Q.prob) (∫ x, shellCut k x * φ x ∂Q.prob) ≤
      B * (1 - ∫ x, shellCut k x ∂Q.prob) := by
  have i : Integrable φ Q.prob := (integrable_const B).mono' d.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using b x)
  have j : Integrable (shellCut k) Q.prob :=
    ((shellCut_smooth k).continuous.integrable_of_hasCompactSupport
      (shellCut_support k))
  have r := j.mul_bdd d.aestronglyMeasurable
    (ae_of_all _ fun x => show ‖φ x‖ ≤ B by simpa using b x)
  rw [Real.dist_eq,← integral_sub i r]
  have y : (∫ _ : Config n, (1:ℝ) ∂Q.prob) = 1 := by simp
  rw [← y,← integral_sub (integrable_const _) j,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (i.sub r).abs
    (((integrable_const _).sub j).const_mul B) (fun x => ?_))
  dsimp only [Pi.sub_apply]
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (shellCut_le _ _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (b x) (sub_nonneg.mpr (shellCut_le _ _))

theorem IntegratedWeak.uniform_bounded_tests
    (g : IntegratedWeak (landauMaster γ n) T P₀ G)
    (w : ∀ f : Config n → ℝ, Integrable f →
      TendstoUniformlyOn (fun m t => ∫ x, f x ∂(F m t).prob)
        (fun t => ∫ x, f x ∂(G t).prob) atTop (Icc 0 T))
    (d : Measurable φ) (b : ∀ x, |φ x| ≤ B) :
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T) := by
  have y : Tendsto (fun k => ∫ x, shellCut k x ∂P₀.prob) atTop (𝓝 1) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := P₀.prob) (fun _ => (1:ℝ))
      (F := fun k => shellCut k) (f := fun _ => (1:ℝ))
      (fun k => (shellCut_smooth k).continuous.aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => by simpa using shell_abs k x)
      (ae_of_all _ shell_limit)
  have p := (abs_nonneg _).trans (b 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  let δ := ε/(4*(B+1))
  have r : 0 < δ := by unfold δ; positivity
  have a : 4*(B+1)*δ = ε := by unfold δ; field_simp
  obtain ⟨k,hk⟩ := (y.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))).exists
  have i : Integrable (shellCut k : Config n → ℝ) :=
    (shellCut_smooth k).continuous.integrable_of_hasCompactSupport (shellCut_support k)
  have j : Integrable (fun x => shellCut k x * φ x) :=
    i.mul_bdd d.aestronglyMeasurable (ae_of_all _ fun x => by simpa using b x)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w _ i) δ r,
    Metric.tendstoUniformlyOn_iff.mp (w _ j) δ r] with m hm h
  intro t ht
  have e := g.invariant_test ht (shellCut_smooth k) (fun l s x => shellCut_hit k l x s)
    (shell_abs k)
  have u := hm t ht
  rw [Real.dist_eq,e] at u
  have l := truncate_bound (F m t) k d b
  rw [dist_comm] at l
  have z := truncate_bound (G t) k d b
  rw [e] at z
  refine (dist_triangle4 _ (∫ x, shellCut k x * φ x ∂(G t).prob)
    (∫ x, shellCut k x * φ x ∂(F m t).prob) _).trans_lt ?_
  have q : 1 - (∫ x, shellCut k x ∂(F m t).prob) ≤ 2*δ := by
    linarith [(abs_lt.mp u).1,(abs_lt.mp u).2]
  linarith [h t ht,mul_le_mul_of_nonneg_left q p,
    mul_le_mul_of_nonneg_left (show 1 - (∫ x, shellCut k x ∂P₀.prob) ≤ δ by linarith) p,
    mul_nonneg p r.le]

theorem Barrier.Approximation.full_limit
    (h : Approximation γ χ T P F) (cut : Truncation χ)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (initial : WeakTests P atTop P₀) (hc : 0 < M)
    (p₀ : ∀ᵐ x, P₀ x ≤ M) (cap : ∀ m, ∀ t ∈ Icc 0 T, ∀ᵐ x, F m t x ≤ M)
    (p : 0 < T) :
    ∃ G : ℝ → PDF (Config n), UniqueIntegrated (landauMaster γ n) T P₀ G ∧
      (∀ φ : Config n → ℝ, Integrable φ →
        TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T)) ∧
      (∀ φ : Config n → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
          (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T)) := by
  obtain ⟨G,g,_⟩ := h.exists_limit cut lo hi initial hc p₀ cap
  have u := g.unique_master lo hi p
  have a (φ : Config n → ℝ) (i : Integrable φ) := h.converges cut lo hi initial hc p₀ cap p u i
  exact ⟨G,u,a,fun _ d _ b => g.uniform_bounded_tests a d b⟩

namespace Appendix

/-- The entire sequence of classical regularizations converges to the unique
weak solution for bounded product data. Both the uniform cap and positive-time
normalization of the regularizations follow from the maximum principle. -/
theorem InitialApproximation.full_limit {P : PDF Velocity} {Q : ℕ → PDF Velocity}
    (h : InitialApproximation P M Q) (m : 0 ≤ M) (b : ∀ᵐ v, P v ≤ M)
    (cut : Truncation χ) (c : Continuous χ) (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (F : ℕ → ℝ → Config n → ℝ) (a : ∀ j, ClassicalSolution γ (radius j) χ T (F j))
    (init : ∀ j, F j 0 = ((Q j).tensor n).val)
    (rhs : ∀ j, ContinuousOn (fun u : ℝ × Config n =>
      regularized γ (radius j) χ n (F j u.1) u.2) (Icc 0 T ×ˢ univ)) :
    ∃ G : ℝ → PDF (Config n), UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
      ∀ φ : Config n → ℝ, Integrable φ ∨ (Measurable φ ∧ ∃ B : ℝ, ∀ x, |φ x| ≤ B) →
        TendstoUniformlyOn (fun j t => ∫ x, F j t x * φ x)
          (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T) := by
  choose U w y v using fun j => regularized_law (a j) cut c z lo hi p.le (init j)
    (h.tensor_cap j n) (rhs j)
  have r : Approximation γ χ T (fun j => (Q j).tensor n) U := w
  have l : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  have k := pdf_tensor_cap (b.mono fun _ e => e.trans l) n
  have t := pow_pos (initialCap_pos m) n
  obtain ⟨G,g,f,d⟩ := r.full_limit cut lo hi (h.tensor_weak n) t k v p
  refine ⟨G,g,fun φ test => ?_⟩
  have e : TendstoUniformlyOn (fun j t => ∫ x, φ x ∂(U j t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) atTop (Icc 0 T) := by
    rcases test with i | ⟨i,B,e⟩
    · exact f φ i
    exact d φ i B e
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e ε he] with j hj
  intro s hs
  have q := hj s hs
  rw [PDF.expect (U j s),y j s hs] at q
  exact q

end Appendix
end KacLandau
end
