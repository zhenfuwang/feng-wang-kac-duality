import KacLandau.SDEDriverProduct
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional Itô isometry for arbitrary pairs of compact observables

The conditional identities on overlapping time intervals give the Gram
matrix for simple predictable integrands. They require no Brownian
representation hypothesis.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace KacLandau.SDE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {U V W : ℝ≥0 → Ω → ℝ} {s t u v : ℝ≥0} {B : Set Ω}

namespace Driver

theorem pull {Z : Ω → ℝ} (a : Martingale U ℱ μ) (i : ∀ t, MemLp (U t) 2 μ)
    (l : s ≤ t) (b : MeasurableSet[ℱ s] B) (m : StronglyMeasurable[ℱ s] Z)
    (z : MemLp Z 2 μ) :
    (∫ q in B, Z q * U t q ∂μ) = ∫ q in B, Z q * U s q ∂μ := by
  have h : Integrable (Z * U t) μ := z.integrable_mul (i t)
  change (∫ q in B, (Z * U t) q ∂μ) = _
  rw [← setIntegral_condExp (ℱ.le s) h b]
  apply integral_congr_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left m h (a.integrable _),
    a.condExp_ae_eq l] with q e f
  exact e.trans (congrArg (Z q * ·) f)

theorem pull_diff {Z : Ω → ℝ} (a : Martingale U ℱ μ) (i : ∀ t, MemLp (U t) 2 μ)
    (l : s ≤ t) (b : MeasurableSet[ℱ s] B) (m : StronglyMeasurable[ℱ s] Z)
    (z : MemLp Z 2 μ) (w : ℝ≥0) :
    (∫ q in B, Z q * (U t q - U w q) ∂μ) = ∫ q in B, Z q * (U s q - U w q) ∂μ := by
  simp_rw [mul_sub]
  erw [integral_sub (z.integrable_mul (i t)).integrableOn
      (z.integrable_mul (i w)).integrableOn,
    integral_sub (z.integrable_mul (i s)).integrableOn
      (z.integrable_mul (i w)).integrableOn,pull a i l b m z]
  rfl

theorem align (a : Martingale U ℱ μ) (i : ∀ t, MemLp (U t) 2 μ)
    (d : Martingale V ℱ μ) (j : ∀ t, MemLp (V t) 2 μ)
    (p : s ≤ u) (r : u ≤ t) (l : u ≤ v) (b : MeasurableSet[ℱ u] B) :
    (∫ q in B, (U t q - U s q) * (V v q - V u q) ∂μ) =
    ∫ q in B, (U (min t v) q - U u q) * (V (min t v) q - V u q) ∂μ := by
  have h : (∫ q in B, (U t q - U s q) * (V v q - V u q) ∂μ) =
      ∫ q in B, (U t q - U u q) * (V v q - V u q) ∂μ := by
    have k (x : ℝ≥0) (hx : x ≤ u) : (∫ q in B, U x q * (V v q - V u q) ∂μ) = 0 := by
      rw [pull_diff d j l b ((a.stronglyAdapted x).mono (ℱ.mono hx)) (i x) u]
      simp
    have z := (j v).sub (j u)
    simp_rw [sub_mul]
    erw [integral_sub ((i t).integrable_mul z).integrableOn ((i s).integrable_mul z).integrableOn,
      integral_sub ((i t).integrable_mul z).integrableOn ((i u).integrable_mul z).integrableOn]
    simp only [Pi.mul_apply,Pi.sub_apply,k s p,k u le_rfl]
  rw [h]
  rcases le_total t v with o|o
  · rw [min_eq_left o]
    exact pull_diff d j o (ℱ.mono r _ b)
      ((a.stronglyAdapted t).sub ((a.stronglyAdapted u).mono (ℱ.mono r))) ((i t).sub (i u)) u
  · rw [min_eq_right o]
    simp_rw [mul_comm _ (V v _ - V u _)]
    exact pull_diff a i o (ℱ.mono l _ b)
      ((d.stronglyAdapted v).sub ((d.stronglyAdapted u).mono (ℱ.mono l))) ((j v).sub (j u)) u

theorem conditional (a : Martingale U ℱ μ) (i : ∀ t, MemLp (U t) 2 μ)
    (d : Martingale V ℱ μ) (j : ∀ t, MemLp (V t) 2 μ)
    (h : Martingale (fun t q => U t q * V t q - W t q) ℱ μ)
    (l : s ≤ t) (b : MeasurableSet[ℱ s] B) :
    (∫ q in B, (U t q - U s q) * (V t q - V s q) ∂μ) =
    ∫ q in B, W t q - W s q ∂μ := by
  have m (x : ℝ≥0) : Integrable (W x) μ := by
    refine (((i x).integrable_mul (j x)).sub (h.integrable x)).congr (ae_of_all _ ?_)
    intro q
    simp
  have g := h.setIntegral_eq l b
  erw [integral_sub ((i s).integrable_mul (j s)).integrableOn (m s).integrableOn,
    integral_sub ((i t).integrable_mul (j t)).integrableOn (m t).integrableOn] at g
  simp only [Pi.mul_apply] at g
  have o (q : Ω) : (U t q - U s q) * (V t q - V s q) =
      U t q * V t q - V s q * U t q - U s q * V t q + V s q * U s q := by ring
  simp_rw [o]
  erw [integral_add ((((i t).integrable_mul (j t)).sub
    ((j s).integrable_mul (i t))).sub ((i s).integrable_mul (j t))).integrableOn
      ((j s).integrable_mul (i s)).integrableOn,
    integral_sub (((i t).integrable_mul (j t)).sub
      ((j s).integrable_mul (i t))).integrableOn ((i s).integrable_mul (j t)).integrableOn,
    integral_sub' ((i t).integrable_mul (j t)).integrableOn ((j s).integrable_mul (i t)).integrableOn,
    integral_sub (m t).integrableOn (m s).integrableOn]
  simp only [Pi.mul_apply,pull a i l b (d.stronglyAdapted s) (j s),
    pull d j l b (a.stronglyAdapted s) (i s)]
  linarith only [g]

end Driver

open Approx
variable {n : ℕ} {γ : ℝ} {f h : Config n → ℝ} {X : ℝ≥0 → Ω → Config n}
  {m : ∀ t, StronglyMeasurable (X t)}

namespace MartingaleSystem
variable (A : MartingaleSystem γ X m μ)
include A

theorem memLp_two (d : ContDiff ℝ 2 f) (j : HasCompactSupport f) (t : ℝ≥0) :
    MemLp (observableMartingale γ X f t) 2 μ :=
  (memLp_two_iff_integrable_sq ((A.mart d j).integrable t).aestronglyMeasurable).mpr
    (A.square_integrable d j t)

theorem conditional_isometry (d : ContDiff ℝ 2 f) (j : HasCompactSupport f)
    (e : ContDiff ℝ 2 h) (k : HasCompactSupport h) (l : s ≤ t)
    (b : MeasurableSet[Filtration.natural X m s] B) :
    (∫ q in B, (observableMartingale γ X f t q - observableMartingale γ X f s q) *
      (observableMartingale γ X h t q - observableMartingale γ X h s q) ∂μ) =
    ∫ q in B, (∫ r in Ioc (s:ℝ) t, bracketDensity γ f h (X r.toNNReal q)) ∂μ := by
  rw [Driver.conditional (A.mart d j) (A.memLp_two d j) (A.mart e k) (A.memLp_two e k)
      (W := bracket γ X f h) (A.product_martingale d j e k) l b]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [(A.bracket_int d j e k t).prod_left_ae] with q i
  exact Driver.prim_gap i s.coe_nonneg (show (s:ℝ) ≤ t from l) le_rfl

end MartingaleSystem
end KacLandau.SDE
end
