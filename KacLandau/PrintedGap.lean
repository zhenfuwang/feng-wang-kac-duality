import KacLandau.PrintedGapScore

/-! # Recovering the initial information up to a uniform local error -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed.Gap

open MaxwellMolecules JointFisher

private theorem scalar {ρ ε Z U W H L J D : ℝ}
    (r : ρ ∈ Ioc (0:ℝ) 1) (e : 0 < ε) (d : 0 < D)
    (z : 0 ≤ Z) (z' : Z ≤ D * ε⁻¹^2) (u : U ≤ D*ε^2)
    (w : 0 ≤ W) (w' : W ≤ J) (h : H ≤ L/ρ^2) (l : 0 ≤ L) :
    2 * (U * Z) + 2 * (H * W) ≤ (2 * D^2 + 2 * (L*J)) / ρ^8 := by
  have a : U*Z ≤ D^2 := (mul_le_mul u z' z (by positivity)).trans_eq (by field_simp)
  have b : H*W ≤ L*J/ρ^2 :=
    (mul_le_mul h w' w (by positivity)).trans_eq (by ring)
  have j := w.trans w'
  have p := r.1
  have s := pow_le_pow_of_le_one p.le r.2 (by decide : 2 ≤ 8)
  have v := pow_le_one₀ p.le r.2 (n := 8)
  have c := div_le_div_of_nonneg_left (mul_nonneg l j) (pow_pos p 8) s
  have f := le_div_self (sq_nonneg D) (pow_pos p 8) v
  rw [add_div,mul_div_assoc,mul_div_assoc]
  linarith only [a,b,c,f]

end KacLandau.Appendix.Printed.Gap

namespace KacLandau.Appendix.Printed
open MaxwellMolecules JointFisher Gap

/-- The main test uses the truncated score only for the particle in the
core. Its missing contribution is controlled by the one-particle score
error and the mass rejected by the mask on the partner particle. -/
theorem initial_gap (A D K : ℝ) (a : 1 ≤ A) (d : 0 < D) (k : 1 ≤ K) :
    ∃ C > 0, ∀ {ρ ε b : ℝ} {p q : Velocity → ℝ}, ρ ∈ Ioc (0:ℝ) 1 →
      ε ∈ Ioc (0:ℝ) 1 → b ∈ Ioc (0:ℝ) 1 → ε^2*A ≤ 1 → Packet ρ ε A p q →
      let R := full b ε p q
      ContDiff ℝ ∞ R → (∀ x, 0 < R x) → Integrable R → (∫ x, R x) ≤ D*ε⁻¹^2 →
      (∀ x, R x ≤ p x + D*ε^4) →
      (∀ i, Integrable (cost b ε p q i) ∧ (∫ x, cost b ε p q i x) ≤ D*ε^2) →
      ∀ w : Field 2, w.val = base p K ε →
        rawFisher (prod R) ≤ ENNReal.ofReal ((∫ x, prod R x * integrand w x) + C / ρ^8) := by
  let L := scoreCap A D
  let J := maskCap A D K
  have l : 0 ≤ L := scoreCap_nn a d
  have j : 0 ≤ J := maskCap_nn a d K
  let M := 2 * D^2 + 2 * (L*J)
  refine ⟨6*M,by unfold M; positivity,?_⟩
  intro ρ ε b p q r e t h s R m n i z f u w y
  let B := fun x => R x * (1 - mask K ε x)^2
  let V := fun (a : Axis) x => R x * score p ε a x^2
  let G (a : Index 2) (x : Plane) :=
    2 * (cost b ε p q a.2 (x a.1) * R (x (other a.1))) +
    2 * (V a.2 (x a.1) * B (x (other a.1)))
  have g (a' : Index 2) : Integrable (G a') ∧ (∫ x, G a' x) ≤ M / ρ^8 := by
    obtain ⟨bi,bj⟩ := mask_budget a d k e t h s m.continuous n f
    obtain ⟨vi,vj⟩ := score_budget a d r.1 e s m.continuous n f a'.2
    obtain ⟨ui,uj⟩ := u a'.2
    obtain ⟨I,E⟩ := error_mass (U := cost b ε p q) (V := V) (B := B) a' i bi ui vi
    exact ⟨I,E.le.trans (scalar r e.1 d (integral_nonneg (fun x => (n x).le)) z uj
      (integral_nonneg (fun x => mul_nonneg (n x).le (sq_nonneg _))) bj vj l)⟩
  refine (Gap.upper ((prod_smooth m).of_le (by simp)) (prod_integral i).1
    (fun _ => mul_pos (n _) (n _)) w G (fun r => (g r).1) (gap_on_prod m n y)).trans
      (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ => (g r).2)).trans_eq ?_
  simp [Finset.sum_const,Index,Axis,nsmul_eq_mul,mul_div_assoc]

end KacLandau.Appendix.Printed
end
