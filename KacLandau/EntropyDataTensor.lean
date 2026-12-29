import KacLandau.EntropyDataLimit

/-! # Initial energy and entropy convergence at every particle number -/

noncomputable section
open MeasureTheory Filter Set Real Finset
open scoped Topology
namespace KacLandau.Appendix

variable {P : PDF Velocity} {Q : ℕ → PDF Velocity} {M : ℝ}

theorem product_energy (i : Integrable kinetic P.prob) (n : ℕ) :
    Integrable energy (P.tensor n).prob ∧
    (∫ x, energy x ∂(P.tensor n).prob) = n * ∫ x, kinetic x ∂P.prob := by
  rw [PDF.prob_tensor]
  have k (j : Fin n) : Integrable (fun x : Config n => kinetic (x j)) (law n P.prob) :=
    (mp_eval P.prob j).integrable_comp_of_integrable i
  have z (j : Fin n) : (∫ x : Config n, kinetic (x j) ∂law n P.prob) =
      ∫ x, kinetic x ∂P.prob := mp_int (mp_eval P.prob j) i
  unfold energy KacLandau.total
  refine ⟨integrable_finsetSum _ (fun j _ => k j),?_⟩
  rw [integral_finsetSum _ (fun j _ => k j)]
  simp only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem product_entropy (i : Integrable kinetic P.prob) (m : 1 ≤ M)
    (b : ∀ᵐ x, P x ≤ M) (n : ℕ) : (P.tensor n).entropy = n * P.entropy := by
  have l := P.log_int m b kinetic_nn i (by simpa using gaussian_int 1 one_pos)
  have k (j : Fin n) : Integrable (fun x : Config n => log (P (x j))) (law n P.prob) :=
    (mp_eval P.prob j).integrable_comp_of_integrable l
  have z (j : Fin n) : (∫ x : Config n, log (P (x j)) ∂law n P.prob) =
      ∫ x, log (P x) ∂P.prob := mp_int (mp_eval P.prob j) l
  rw [PDF.entropy_eq,PDF.entropy_eq,PDF.prob_tensor,integral_congr_ae (P.tensor_log n),
    integral_finsetSum _ (fun j _ => k j)]
  simp only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

structure Prepared (P : PDF Velocity) (M : ℝ) (Q : ℕ → PDF Velocity) : Prop
    extends InitialApproximation P M Q where
  energy : ∀ n, Tendsto (fun j => ∫ x, KacLandau.energy x ∂((Q j).tensor n).prob)
    atTop (𝓝 (∫ x, KacLandau.energy x ∂(P.tensor n).prob))
  entropy : ∀ n, Tendsto (fun j => ((Q j).tensor n).entropy) atTop (𝓝 (P.tensor n).entropy)

/-- One family of smooth Gaussian perturbations suffices for all N. -/
theorem prepared_data (ip : Integrable kinetic P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ Q : ℕ → PDF Velocity, Prepared P M Q := by
  obtain ⟨Q,h,a⟩ := weighted_sequence ip m b
  obtain ⟨iq,e,l⟩ := weighted_limit ip m h a
  refine ⟨Q,h,fun n => ?_,fun n => ?_⟩
  · rw [(product_energy ip n).2]
    exact (e.const_mul (n:ℝ)).congr fun j => (product_energy (iq j) n).2.symm
  have u : 1 ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  rw [product_entropy ip (le_max_left 1 M) (b.mono fun _ hx => hx.trans (le_max_right _ _)) n]
  exact (l.const_mul (n:ℝ)).congr fun j =>
    (product_entropy (iq j) u (ae_of_all _ (h.cap j)) n).symm

end KacLandau.Appendix
end
