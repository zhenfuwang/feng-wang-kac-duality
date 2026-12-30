import KacLandau.HardNormal
import KacLandau.HardPerturb

/-! # Normalized Gaussian data with a prescribed inner pairing -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.HardScale

open Appendix
variable {P : PDF Velocity} {γ : ℝ}

/-- In cutoff units the density cap and Fisher budget are uniform.
In the original variables the mass, momentum and energy are exactly
those of the normalized initial data of the paper. -/
theorem balanced_data (h : ContDiff ℝ ∞ P.val) (k : HasCompactSupport P.val)
    (sym : ∀ v, P (-v) = P v) (i : FiniteFisher γ P) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : 0 < ε, ε ≤ 1 →
      ∀ {φ : Config 2 → ℝ}, Continuous φ → HasCompactSupport φ → ∀ {η : ℝ}, 0 < η →
      ∃ Q : PDF Velocity, ContDiff ℝ ∞ Q.val ∧ GaussianBounds (dilate p Q) ∧
      NormalEnergy (dilate p Q) ∧ (∫ v : Velocity, v ∂(dilate p Q).prob) = 0 ∧
      (∀ γ, FiniteFisher γ (dilate p Q)) ∧
      (∀ x, Q.tensor 2 x ≤ M) ∧ (Q.tensor 2).jointFisher ≤ ENNReal.ofReal C ∧
      |(∫ x, φ x ∂(Q.tensor 2).prob) - ∫ x, φ x ∂(P.tensor 2).prob| < η := by
  obtain ⟨C,c,w⟩ := adjusted_fisher h k i
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous h.continuous
  have cap (x) := (le_abs_self (P x)).trans (b x)
  have r : 0 < B + Equilibrium.cap :=
    add_pos_of_nonneg_of_pos ((P.nonneg 0).trans (cap 0)) (zero_lt_one.trans_le Equilibrium.cap_one)
  refine ⟨C,_,c,pow_pos r 2,?_⟩
  filter_upwards [correct_energy h k] with ε he
  intro p q φ a u η e
  obtain ⟨δ,d,t,y⟩ := adjust_uniform P a u e
  obtain ⟨L,l,j,g⟩ := he p d t
  let R := mix d P (dilate l P)
  have dr : ContDiff ℝ ∞ R.val := mix_smooth d h (dilate_smooth l h)
  have kr : HasCompactSupport R.val := k.mul_left.add (dilate_compact l k).mul_left
  have er (v) : R (-v) = R v := by simp only [R,mix_apply,dilate_apply,smul_neg,sym]
  obtain ⟨N,Z⟩ := normal_perturb p d er g
  refine ⟨perturb p d R,mix_smooth _ dr (dilate_smooth _ maxwell_smooth),?_,N,Z,?_,
    perturb_cap p q _ (spread_cap l j cap d) 2,w p q _ t l j,y (dilate l P) (dilate (inv_pos.mpr p) Equilibrium.law)⟩
  · rw [perturb_physical]
    exact mix_gaussian d t (dilate_smooth p dr) (dilate_compact p kr)
  rw [perturb_physical]
  exact mix_initial d t (dilate_smooth p dr) (dilate_compact p kr)

end KacLandau.HardScale
end
