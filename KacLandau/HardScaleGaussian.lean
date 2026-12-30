import KacLandau.HardScaleMixture

/-!
# Gaussian perturbations in the original and rescaled variables

For every fixed ε the one-particle perturbation is a small multiple of
the fixed Maxwellian in physical variables. In cutoff units its variance
is ε⁻². Both its density cap and its Fisher information are bounded
independently of ε for 0 < ε ≤ 1.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ContDiff ENNReal
namespace KacLandau.HardScale

open Appendix
variable {P Q : PDF Velocity} {δ ε M γ : ℝ} {n : ℕ}

theorem dilate_compact (p : 0 < ε) (k : HasCompactSupport P.val) :
    HasCompactSupport (dilate p P).val :=
  (k.comp_homeomorph (Homeomorph.smul (Units.mk0 ε⁻¹ (inv_ne_zero p.ne')))).mul_left

/-- The one-particle density in cutoff units. -/
def perturb (p : 0 < ε) (d : δ ∈ Icc (0:ℝ) 1) (P : PDF Velocity) :=
  mix d P (dilate (inv_pos.mpr p) Equilibrium.law)

theorem perturb_eq (p : 0 < ε) (d : δ ∈ Icc (0:ℝ) 1) (P : PDF Velocity) :
    perturb p d P = dilate (inv_pos.mpr p) (mix d (dilate p P) Equilibrium.law) := by
  rw [dilate_mix,dilate_inv]
  rfl

theorem perturb_physical (p : 0 < ε) (d : δ ∈ Icc (0:ℝ) 1) (P : PDF Velocity) :
    dilate p (perturb p d P) = mix d (dilate p P) Equilibrium.law := by
  rw [perturb,dilate_mix]
  have e : dilate p (dilate (inv_pos.mpr p) Equilibrium.law) = Equilibrium.law := by
    simpa only [inv_inv] using dilate_inv (inv_pos.mpr p) Equilibrium.law
  rw [e]

theorem perturb_cap (p : 0 < ε) (q : ε ≤ 1) (d : δ ∈ Icc (0:ℝ) 1)
    (b : ∀ x, P x ≤ M) (n : ℕ) (x : Config n) :
    (perturb p d P).tensor n x ≤ (M + Equilibrium.cap)^n := by
  have a (x : Velocity) : perturb p d P x ≤ M + Equilibrium.cap := by
    rw [perturb,mix_apply]
    refine add_le_add ((mul_le_of_le_one_left (P.nonneg _) (sub_le_self _ d.1)).trans (b x))
      ((mul_le_of_le_one_left ((dilate _ _).nonneg _) d.2).trans ?_)
    rw [dilate_apply,inv_pow,inv_inv]
    exact (mul_le_of_le_one_left (Equilibrium.law.nonneg _)
      (pow_le_one₀ p.le q)).trans (Equilibrium.bounded _)
  rw [PDF.tensor_apply]
  simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s := univ)
    (f := fun i => perturb p d P (x i)) (g := fun _ => M + Equilibrium.cap)
    (fun i _ => (perturb p d P).nonneg _) (fun i _ => a _)

private theorem common_bound (f : FiniteFisher γ P) :
    ∃ C : ℝ, 0 < C ∧ (P.tensor 1).jointFisher ≤ ENNReal.ofReal C ∧
      (Equilibrium.law.tensor 1).jointFisher ≤ ENNReal.ofReal C := by
  obtain ⟨s,i⟩ := f
  obtain ⟨g,j⟩ := Equilibrium.fisher γ
  refine ⟨1 + information γ P s + information γ Equilibrium.law g,?_,?_,?_⟩
  · linarith [information_nn γ P s,information_nn γ Equilibrium.law g]
  · refine (i.tensor_jointFisher_le 1).trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
    linarith [information_nn γ Equilibrium.law g]
  refine (j.tensor_jointFisher_le 1).trans (ENNReal.ofReal_le_ofReal ?_)
  norm_num
  linarith [information_nn γ P s]

theorem spread_fisher {L A : ℝ} (l : 0 < L) (u : 1 ≤ L)
    (b : (P.tensor 1).jointFisher ≤ ENNReal.ofReal A) :
    ((dilate l P).tensor 1).jointFisher ≤ ENNReal.ofReal A := by
  rw [← dilate_tensor,dilate_fisher]
  have w : ENNReal.ofReal (L⁻¹^2) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ u))
  exact (mul_le_of_le_one_left bot_le w).trans b

theorem spread_cap {L : ℝ} (l : 0 < L) (u : 1 ≤ L) (b : ∀ x, P x ≤ M)
    (d : δ ∈ Icc (0:ℝ) 1) (x : Velocity) : mix d P (dilate l P) x ≤ M := by
  have w : dilate l P x ≤ M := by
    rw [dilate_apply,← inv_pow]
    exact (mul_le_of_le_one_left (P.nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ u))).trans (b _)
  exact (add_le_add (mul_le_mul_of_nonneg_left (b x) (sub_nonneg.mpr d.2))
    (mul_le_mul_of_nonneg_left w d.1)).trans_eq (by ring)

/-- Adding a dilute copy to correct the energy and then a Gaussian for
strict positivity costs a uniformly bounded amount of information. -/
theorem adjusted_fisher (h : ContDiff ℝ ∞ P.val) (k : HasCompactSupport P.val)
    (f : FiniteFisher γ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε δ L : ℝ} (p : 0 < ε), ε ≤ 1 →
      ∀ (d : δ ∈ Icc (0:ℝ) 1), 0 < δ → ∀ (l : 0 < L), 1 ≤ L →
      ((perturb p d (mix d P (dilate l P))).tensor 2).jointFisher ≤ ENNReal.ofReal C := by
  obtain ⟨A,a,b,c⟩ := common_bound f
  refine ⟨2 * A,by positivity,?_⟩
  intro ε δ L p q d u l y
  let R := mix d P (dilate l P)
  have dr : ContDiff ℝ ∞ R.val := mix_smooth d h (dilate_smooth l h)
  have kr : HasCompactSupport R.val := k.mul_left.add (dilate_compact l k).mul_left
  have r := mix_initial d u (dilate_smooth p dr) (dilate_compact p kr) γ
  have w := spread_fisher (inv_pos.mpr p) (one_le_inv₀ p |>.mpr q) c
  have t : ((perturb p d R).tensor 1).jointFisher ≤ ENNReal.ofReal A :=
    mix_one_le d a.le (mix_one_le d a.le b (spread_fisher l y b)) w
  rw [perturb_eq,dilated_factor r,← perturb_eq]
  refine (mul_le_mul_right t _).trans ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  norm_num

end KacLandau.HardScale
end
