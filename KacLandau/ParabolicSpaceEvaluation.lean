import KacLandau.ParabolicSpaceGraph

/-! # Graph bounds for density and its first two spatial derivatives -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

theorem graph_smooth (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (X : graph (smooth_core c)) :
    ContDiff ℝ 2 (valueAt (X.val 0)) ∧ valueAt (X.val 0) =ᵐ[volume] X.val 0 := by
  have h := graph_nearby p c nn X.val X.property
  have y : Nearby 0 (X.val 0) := fun _ d => (h _ d).lower.lower
  exact ⟨by simpa using y.regular h,y.ae⟩

structure Differential (D : (Config n → ℝ) → Config n → ℝ) : Prop where
  cont : ∀ u, ContDiff ℝ 2 u → Continuous (D u)
  formula : ∀ ψ, CoreTest ψ → ∃ φ, CoreTest φ ∧ ∀ u, ContDiff ℝ 2 u →
    (∫ x, D u x * ψ x) = ∫ x, u x * φ x

theorem Differential.identity (n : ℕ) : Differential (id : (Config n → ℝ) → Config n → ℝ) :=
  ⟨fun _ d => d.continuous,fun ψ q => ⟨ψ,q,fun _ _ => rfl⟩⟩

theorem Differential.first (a : Config n) : Differential (dir a) := by
  refine ⟨fun _ d => (dir_d _ d).continuous,fun ψ q =>
    ⟨-dir a ψ,⟨(q.der _).smooth.neg,(q.der _).compact.neg⟩,fun u d => ?_⟩⟩
  simp only [Pi.neg_apply,mul_neg,integral_neg]
  simpa only [mul_comm] using parts a q.one q.compact (d.of_le (by decide))

theorem Differential.second (a b : Config n) : Differential (fun u => dir a (dir b u)) := by
  refine ⟨fun _ d => dir_cont _ (dir_d _ d),fun ψ q =>
    ⟨_,(q.der a).der b,fun u d => ?_⟩⟩
  have h := parts a q.one q.compact (dir_d b d)
  have j := parts b (q.der a).one (q.der a).compact (d.of_le (by decide))
  rw [j,neg_neg] at h
  simpa only [mul_comm] using h

theorem Differential.evaluation {D : (Config n → ℝ) → Config n → ℝ} (r : Differential D)
    (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r) (j : CoreTest θ) :
    ∃ B : graph (smooth_core c) →L[ℝ] BC n, ∀ X x,
      B X x = θ x * D (valueAt (X.val 0)) x := by
  have k (X) := j.smooth.continuous.mul (r.cont _ (graph_smooth p c nn X).1)
  refine local_map _ _ k (fun X => ?_) fun ψ q => ?_
  · have z : HasCompactSupport (fun x => θ x * D (valueAt (X.val 0)) x) := j.compact.mul_right
    exact z.exists_bound_of_continuous (k X)
  obtain ⟨φ,h,y⟩ := r.formula _ (q.mul j.smooth)
  refine ⟨h.lp.toLp φ,fun X => ?_⟩
  obtain ⟨d,a⟩ := graph_smooth p c nn X
  rw [hilbert_pair]
  refine Eq.trans ?_ ((y _ d).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
  exact integral_congr_ae (a.mono fun _ e => congrArg (· * _) e)

end KacLandau.Parabolic.Interior
end
