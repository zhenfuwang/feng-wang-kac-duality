import KacLandau.HierarchyPhysicalExtForm
import KacLandau.HierarchyPhysicalBound

/-! # Bounded elliptic extension of the physical coefficients

The cutoff for the extension depends on one velocity at a time.
It equals one on each coordinate projection of the larger energy shell.
This keeps the ellipticity constant from the one-particle estimate,
while allowing the derivative bounds to depend on the shell.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange
open Bridge Bridge.Moll

variable {γ M s T : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}

namespace PhysicalExt

theorem entry (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (κ : ℝ) (θ : ContDiffBump (0 : Velocity)) (i j : Index n) :
    RegularEntry (extended γ f s T κ θ i j) := by
  unfold extended
  by_cases d : i.1 = j.1
  · simp only [ite_eq_left d]
    exact regular_blend _ θ (diagonal κ i.2 j.2)
      (PhysicalBound.a_bound h mom hs st i.2 j.2 θ.rOut_pos.le) i.1
  simp only [ite_eq_right d]
  exact regular_zero

theorem drift_entry (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (θ : ContDiffBump (0 : Velocity)) (i : Index n) :
    RegularEntry (extendedDrift γ f s T θ i) :=
  regular_blend _ θ 0 (PhysicalBound.b_bound h mom hs st i.2 θ.rOut_pos.le) i.1

theorem common_lipschitz {H : Index n → Index n → ℝ → Config n → ℝ}
    (h : ∀ i j, RegularEntry (H i j)) :
    ∃ C : ℝ≥0, ∀ t i j, LipschitzWith C (H i j t) := by
  let K (p : Index n × Index n) := (h p.1 p.2).lipschitz.choose
  refine ⟨Finset.univ.sup K,fun t i j => ((h i j).lipschitz.choose_spec t).weaken ?_⟩
  exact Finset.le_sup (f := K) (Finset.mem_univ (i,j))

theorem bump_exists (n k : ℕ) :
    ∃ θ : ContDiffBump (0 : Velocity), ∀ x, hood n k x ≠ 0 → ∀ i, θ (x i) = 1 := by
  have h : IsCompact (tsupport (hood n k)) := (larger n k).choose_spec.2.1
  obtain ⟨R,b⟩ := h.isBounded.subset_closedBall (0 : Config n)
  let S := max 1 R
  have p : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  let θ : ContDiffBump (0 : Velocity) := ⟨S,S+1,p,lt_add_one _⟩
  refine ⟨θ,fun x hx i => θ.one_of_mem_closedBall ?_⟩
  have l := b (subset_tsupport _ hx)
  rw [mem_closedBall,dist_zero_right] at l ⊢
  exact (norm_le_pi_norm x i).trans (l.trans (le_max_right _ _))

end PhysicalExt

open PhysicalExt in
theorem physical_extension (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0))
    (hs : 0 < s) (st : s < T) (n k : ℕ) :
    ∃ (κ : ℝ) (C : ℝ≥0) (H : Index n → Index n → ℝ → Config n → ℝ)
      (B : Index n → ℝ → Config n → ℝ),
      0 < κ ∧
      (∀ i j t x, hood n k x ≠ 0 → H i j t x = block γ f i j (max s (min t T)) x) ∧
      (∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (H i j t)) ∧
      (∀ᵐ t ∂times T, Elliptic κ (fun i j => H i j t)) ∧
      (∀ i j, Coefficient (basisAt j) (H i j)) ∧
      (∀ i, Coefficient (basisAt i) (B i)) ∧
      (∀ t ∈ Ioc s T, ∀ i x, hood n k x ≠ 0 → B i t x = bBar γ (f t).val (x i.1) i.2) := by
  obtain ⟨θ,d⟩ := bump_exists n k
  obtain ⟨κ,_,kp,e⟩ := Expansion.uniform h mom T 0 θ.rOut_pos.le
  have m := entry (n := n) h mom hs st κ θ
  obtain ⟨C,b⟩ := common_lipschitz m
  refine ⟨κ,C,extended γ f s T κ θ,extendedDrift γ f s T θ,kp,?_,ae_of_all _ b,
    ae_of_all _ (extended_elliptic θ (fun t ht x hx => (e t ht x hx).1) hs st),
    fun i j => (m i j).coefficient _,fun i => (drift_entry h mom hs st θ i).coefficient _,?_⟩
  · intro i j t x hx
    simp only [extended,blendedMatrix,PhysicalExt.blend,d x hx,one_mul,block]
    split <;> ring
  intro t ht i x hx
  simp [extendedDrift,PhysicalExt.blend,d x hx,min_eq_left ht.2,max_eq_right ht.1.le]

end KacLandau.Hierarchy.Exchange
end
