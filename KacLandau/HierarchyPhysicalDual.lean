import KacLandau.HierarchyPhysicalPrice

/-! # Recovering weighted square integrability by testing truncations -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


open scoped ENNReal

theorem recover_norm {g : Config n → ℝ} (m : Measurable g)
    (h : ∀ ψ : Config n → ℝ, Measurable ψ → HasCompactSupport ψ →
      (∃ B, ∀ x, ‖ψ x‖ ≤ B) →
      |∫ x, ψ x * g x ∂law n P.prob| ≤ A * √(normSq P.prob ψ)) :
    MemLp g 2 (law n P.prob) ∧ normSq P.prob g ≤ A^2 := by
  let μ := law n P.prob
  let S (k : ℕ) := {x | ‖g x‖ ≤ (k:ℝ)} ∩ Metric.closedBall 0 (k:ℝ)
  have y (k) : MeasurableSet (S k) :=
    (measurableSet_le m.norm measurable_const).inter Metric.isClosed_closedBall.measurableSet
  have q (k) : IntegrableOn (fun x => g x ^ 2) (S k) μ ∧
      (∫ x in S k, g x ^ 2 ∂μ) ≤ A^2 := by
    let ψ := (S k).indicator g
    have a : Measurable ψ := m.indicator (y k)
    have d : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (k:ℝ))
        (support_indicator_subset.trans inter_subset_right)
    have b (x) : ‖ψ x‖ ≤ (k:ℝ) := by
      by_cases hx : x ∈ S k
      · rw [show ψ x = g x from indicator_of_mem hx _]
        exact hx.1
      simp [ψ,hx]
    have i : MemLp ψ 2 μ := MemLp.of_bound a.aestronglyMeasurable k (ae_of_all _ b)
    have u : (fun x => ψ x ^ 2) = (S k).indicator (fun x => g x ^ 2) := by
      funext x
      by_cases hx : x ∈ S k <;> simp [ψ,hx]
    have e : (fun x => ψ x * g x) = fun x => ψ x ^ 2 := by
      funext x
      by_cases hx : x ∈ S k <;> simp [ψ,hx,sq]
    have l := (le_abs_self _).trans (h ψ a d ⟨_,b⟩)
    rw [e] at l
    have j := i.integrable_sq
    rw [u] at j
    refine ⟨(integrable_indicator_iff (y k)).mp j,?_⟩
    rw [← integral_indicator (y k),← u]
    have p : 0 ≤ normSq P.prob ψ := integral_nonneg fun _ => sq_nonneg _
    change normSq P.prob ψ ≤ A * √(normSq P.prob ψ) at l
    change normSq P.prob ψ ≤ A^2
    nlinarith [Real.sq_sqrt p,sq_nonneg (A - √(normSq P.prob ψ))]
  have cov : ⋃ k, S k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := exists_nat_gt (max ‖g x‖ (dist x 0))
    exact mem_iUnion.mpr ⟨k,(le_max_left _ _).trans hk.le,(le_max_right _ _).trans hk.le⟩
  have mono : Monotone S := fun i j l z x =>
    ⟨(show ‖g z‖ ≤ (i:ℝ) from x.1).trans (Nat.cast_le.mpr l),
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr l) x.2⟩
  have nn := ae_of_all μ fun x => sq_nonneg (g x)
  have l : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ≤ ENNReal.ofReal (A^2) := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← cov,mono.measure_iUnion]
    apply iSup_le
    intro k
    rw [withDensity_apply _ (y k),
      ← ofReal_integral_eq_lintegral_ofReal (q k).1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (q k).2
  have j : Integrable (fun x => g x ^ 2) μ :=
    ⟨(m.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nn).mpr
      (l.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal j nn] at l
  exact ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr j,
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp l⟩

end Physical

end KacLandau.Hierarchy.Exchange
end
