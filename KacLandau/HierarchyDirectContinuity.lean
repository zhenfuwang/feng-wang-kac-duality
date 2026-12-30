import KacLandau.HierarchyDirectSlot

/-! # Strong continuity of the twice integrated exchange form -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}

theorem charge_swap (s : Slice γ M L P) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob))
    (l : Measurable ψ) (j : MemLp ψ 2 (law (n+1) P.prob)) :
    bilinear γ P φ ψ = bilinear γ P ψ φ := by
  have y := split_mp P n
  have r := i.comp_measurePreserving y
  have t := j.comp_measurePreserving y
  unfold bilinear
  congr 1
  funext k
  simp only [neg_mul,integral_neg,slot_flip s (ε := shrink k) ⟨shrink_pos k,shrink_le k⟩
    (u := split φ) (m.comp y.measurable) r (w := split ψ) (l.comp y.measurable) t]
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _))

theorem charge_diff (s : Slice γ M L P) (m : Measurable φ) (i : MemLp φ 2 (law (n+1) P.prob))
    (l : Measurable ψ) (j : MemLp ψ 2 (law (n+1) P.prob)) :
    |bilinear γ P φ φ - bilinear γ P ψ ψ| ≤
      price M L * (√(normSq P.prob φ) + √(normSq P.prob ψ)) * √(normSq P.prob (φ - ψ)) := by
  have e : (φ - ψ) =ᵐ[law (n+1) P.prob] fun x => (-1:ℝ) * ψ x + φ x :=
    ae_of_all _ fun _ => by simp [sub_eq_neg_add]
  have a := bilinear_linear s m i j i _ e
  have c := bilinear_linear s l j j i _ e
  rw [charge_swap s l j m i] at c
  rw [show bilinear γ P φ φ - bilinear γ P ψ ψ =
    bilinear γ P φ (φ-ψ) + bilinear γ P ψ (φ-ψ) by rw [a,c]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (bilinear_norm s m i (i.sub j))
    (bilinear_norm s l j (i.sub j))).trans_eq ?_)
  ring

theorem loss_limit {V : ℕ → Config (n+1) → ℝ} (s : Good γ M L P b)
    (m : ∀ j, Measurable (V j)) (a : Measurable φ) (d : Strong (law (n+1) P.prob) V φ) :
    Tendsto (fun j => loss γ P b (V j) (V j)) atTop (𝓝 (loss γ P b φ φ)) := by
  have t : Tendsto (fun j => normSq P.prob (V j)) atTop (𝓝 (normSq P.prob φ)) := by
    simpa only [normSq,sq] using d.pair d
  have y : Tendsto (fun j => normSq P.prob (V j - φ)) atTop (𝓝 0) := d.tendsto
  have r (C : ℝ) : Tendsto (fun j =>
      C * (√(normSq P.prob (V j)) + √(normSq P.prob φ)) * √(normSq P.prob (V j - φ)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using
      (((t.sqrt.add_const (√(normSq P.prob φ))).const_mul C).mul y.sqrt)
  have h : Tendsto (fun j => bilinear γ P (V j) (V j)) atTop (𝓝 (bilinear γ P φ φ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      (Real.norm_eq_abs _).le.trans (charge_diff s.density (m j) (d.lp j) a d.limit)) (r _)
  apply h.add
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
    (Real.norm_eq_abs _).le.trans (same_diff (rest_lp s) (d.lp j) d.limit)) (r _)

def exchange (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ) (φ : Config (n+1) → ℝ) :=
  ∑ i, loss γ P b (φ ∘ place i) (φ ∘ place i)

theorem exchange_limit {V : ℕ → Config (n+1) → ℝ} (s : Good γ M L P b)
    (m : ∀ j, Measurable (V j)) (a : Measurable φ) (d : Strong (law (n+1) P.prob) V φ) :
    Tendsto (fun j => exchange γ P b (V j)) atTop (𝓝 (exchange γ P b φ)) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  have r := place_mp P i
  refine loss_limit s (fun j => (m j).comp r.measurable) (a.comp r.measurable)
    ⟨fun j => (d.lp j).comp_measurePreserving r,d.limit.comp_measurePreserving r,?_⟩
  exact d.tendsto.congr fun j => (mp_int r ((d.lp j).sub d.limit).integrable_sq).symm

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
