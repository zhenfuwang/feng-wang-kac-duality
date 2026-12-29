import KacLandau.EntropyRootDissipation

/-!
# Uniqueness in the entropy class for collision equilibria

A strictly positive density whose logarithm is a smooth collision
invariant minimizes entropy among the laws sharing that invariant.
Conservation and the entropy inequality therefore force stationarity.
The argument works for all interaction powers, including Coulomb.
-/

noncomputable section
open MeasureTheory Filter Set Real
namespace KacLandau

private theorem entropy_gap {q p : ℝ} (a : 0 ≤ q) (b : 0 < p) (h : q ≠ p) :
    0 < q * log q - q * log p + p - q := by
  rcases a.eq_or_lt with e|e
  · simpa [← e] using b
  have k := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos b e) (fun z => h (((div_eq_one_iff_eq e.ne').mp z).symm))) e
  rw [log_div b.ne' e.ne',mul_sub,mul_sub,mul_div_cancel₀ _ e.ne'] at k
  linarith

theorem PDF.rigidity {X : Type*} [MeasureSpace X] {P Q : PDF X}
    (p : ∀ x, 0 < P x)
    (i : Integrable (fun x => log (Q x)) Q.prob)
    (j : Integrable (fun x => log (P x)) Q.prob)
    (h : Q.entropy ≤ ∫ x, log (P x) ∂Q.prob) : Q.prob = P.prob := by
  let F (x) := Q x * log (Q x) - Q x * log (P x) + P x - Q x
  have a := Q.expect_int.mp i
  have b := Q.expect_int.mp j
  have c : Integrable F := ((a.sub b).add P.int).sub Q.int
  have d (x) : 0 ≤ F x := by
    by_cases e : Q x = P x
    · simp [F,e]
    exact (entropy_gap (Q.nonneg x) (p x) e).le
  have e : (∫ x, F x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg d)
    unfold F
    erw [integral_sub ((a.sub b).add P.int) Q.int,integral_add' (a.sub b) P.int,
      integral_sub' a b,P.mass,Q.mass]
    rw [PDF.entropy,Q.expect] at h
    linarith
  have r := (integral_eq_zero_iff_of_nonneg d c).mp e
  apply withDensity_congr_ae
  filter_upwards [r] with x hx
  have y : Q x = P x := by
    by_contra z
    exact (entropy_gap (Q.nonneg x) (p x) z).ne' hx
  exact congrArg ENNReal.ofReal y

namespace IntegratedWeak

variable {n : ℕ} {γ T : ℝ} {P : PDF (Config n)} {F : ℝ → PDF (Config n)}

theorem stationary_of_entropy (a : IntegratedWeak (landauMaster γ n) T P F)
    (p : ∀ x, 0 < P x) (d : ContDiff ℝ 2 (fun x => log (P x)))
    (r : ∀ l s x, P (hit l s x) = P x) (ip : Integrable energy P.prob)
    (h : ∀ t ∈ Icc 0 T, (F t).entropy ≤ P.entropy) :
    ∀ t ∈ Icc 0 T, (F t).prob = P.prob := by
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · rw [← e,a.initial]
  have z := e.trans_le ht.2
  obtain ⟨M,_,b⟩ := a.cap z
  have y (s) (hs : s ∈ Icc 0 T) : Integrable (fun x => log (F s x)) (F s).prob :=
    (F s).log_int (le_max_left 1 M) ((b s hs).mono fun _ hx => hx.trans (le_max_right _ _))
      energy_nn (a.momentum_energy hs ip).2.1 (Barrier.energy_gaussian _)
  have c : Integrable (fun x => log (P x)) P.prob := by
    have f := y 0 (left_mem_Icc.mpr z.le)
    rw [a.initial] at f
    have z : ∀ᵐ x ∂P.prob, F 0 x = P x := P.ac.ae_le (PDF.same a.initial)
    exact f.congr (z.mono fun _ hx => congrArg log hx)
  obtain ⟨u,v⟩ := a.invariant_mean ht d (fun l s x => congrArg log (r l s x)) c
  exact PDF.rigidity p (y t ht) u ((h t ht).trans_eq ((P.entropy_eq).trans v.symm))

/-- Maxwellian product data are stationary in the entropy class for
every particle number and every interaction exponent. -/
theorem maxwellian_of_entropy
    (a : IntegratedWeak (landauMaster γ n) T (Equilibrium.law.tensor n) F)
    (h : ∀ t ∈ Icc 0 T, (F t).entropy ≤ (Equilibrium.law.tensor n).entropy) :
    ∀ t ∈ Icc 0 T, (F t).prob = (Equilibrium.law.tensor n).prob := by
  have p := Appendix.Restart.gauss_pos (n := n)
  have d : ContDiff ℝ 2 (Equilibrium.law.tensor n).val :=
    (Appendix.Restart.gauss_smooth n).of_le (by norm_cast)
  refine a.stationary_of_entropy p (d.log (fun x => (p x).ne')) ?_
    (Barrier.Entropy.initial_energy (Q := Equilibrium.law) ⟨1,1,one_pos,fun _ => by simp⟩ n) h
  intro l s x
  have z (y : Config n) := Barrier.Entropy.product_gaussian 1 y
  simp only [one_mul,← PDF.tensor_apply] at z
  rw [z,z]
  simp only [Barrier.Entropy.gaussian,scale_hit_energy]

end IntegratedWeak
end KacLandau
end
