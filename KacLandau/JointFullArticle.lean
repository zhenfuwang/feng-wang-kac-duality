import KacLandau.JointFullWeak
import KacLandau.JointFisherTensor

/-! # Appendix A. Full joint Fisher control for product initial laws

The estimates apply to every time slice and to the complete potential range.
They use the weak initial score and require no positive lower bound on the
initial density. The weak score in the conclusion is on configuration space.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau
open JointFisher

variable {n : ℕ} {M T γ t : ℝ} {P : PDF Velocity} {F : ℝ → PDF (Config n)}
  {p : Velocity → Vec}

theorem tensor_exchangeable (P : PDF Velocity) (n : ℕ) :
    Exchangeable (P.tensor n).prob := by
  rw [PDF.prob_tensor]
  exact fun σ => mp_block P.prob σ.injective

theorem IntegratedWeak.jointFisher_tensor
    (g : IntegratedWeak (landauMaster γ n) T (P.tensor n) F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    AntitoneOn (fun t => (F t).jointFisher) (Icc 0 T) :=
  g.jointFisher_antitone_exchangeable lo hi (tensor_exchangeable P n)

theorem IntegratedWeak.jointFisher_bound
    (g : IntegratedWeak (landauMaster γ n) T (P.tensor n) F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (d : InitialScore γ P p) (ht : t ∈ Icc 0 T) :
    (F t).jointFisher ≤ ENNReal.ofReal (n * ∫ v, vecSq (p v) ∂P.prob) :=
  (g.jointFisher_le_exchangeable lo hi (tensor_exchangeable P n) ht).trans_eq
    (d.tensor_jointFisher n)

theorem IntegratedWeak.jointScore
    (g : IntegratedWeak (landauMaster γ n) T (P.tensor n) F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (d : InitialScore γ P p) (ht : t ∈ Icc 0 T) :
    ∃ w : Scores (F t), WeakScore (F t) w ∧
      (∫ x, ‖w x‖^2 ∂(F t).prob) ≤ n * ∫ v, vecSq (p v) ∂P.prob := by
  have b := g.jointFisher_bound lo hi d ht
  obtain ⟨w,h⟩ := finite_iff.mp (b.trans_lt ENNReal.ofReal_lt_top).ne
  rw [h.eq_integral] at b
  exact ⟨w,h,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ => vecSq_nn _))).mp b⟩

/-- Existence, uniqueness, exchangeability, Fisher monotonicity and the
quantitative score estimate using only the corresponding initial assumptions. -/
theorem Appendix.master_jointFisher
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (hT : 0 < T)
    (b : ∀ᵐ v, P v ≤ M) (d : InitialScore γ P p) (n : ℕ) :
    ∃ G : ℝ → PDF (Config n),
      UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
      (∀ t ∈ Icc 0 T, Exchangeable (G t).prob) ∧
      AntitoneOn (fun t => (G t).jointFisher) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ w : Scores (G t), WeakScore (G t) w ∧
        (∫ x, ‖w x‖^2 ∂(G t).prob) ≤ n * ∫ v, vecSq (p v) ∂P.prob := by
  obtain ⟨G,g⟩ := well_posed lo hi hT (P := P.tensor n) (pdf_tensor_cap b n)
  have a := g.toIntegratedWeak
  exact ⟨G,g,fun _ ht => Angular.Full.exchange a lo hi (tensor_exchangeable P n) ht,
    a.jointFisher_tensor lo hi,fun _ ht => a.jointScore lo hi d ht⟩

/-- The same estimate for the bounded-test formulation of the paper. -/
theorem Article.jointFisher {H : Ensemble} (range : γ ∈ Icc (-3) 1) (hT : 0 < T)
    (master : CbFamily γ T P H) (d : InitialScore γ P p) (n : ℕ) (hn : 0 < n) :
    AntitoneOn (fun t => (H n t).jointFisher) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, (H n t).jointFisher ≤
        ENNReal.ofReal (n * ∫ v, vecSq (p v) ∂P.prob) := by
  have a := (integrated_iff hT (fun φ k j => (master_consistent range.1 range.2 n φ k j).int')).mpr
    ((master n hn).toCbWeak.compact hT)
  exact ⟨a.jointFisher_tensor range.1 range.2,fun _ ht => a.jointFisher_bound range.1 range.2 d ht⟩

end KacLandau
end
