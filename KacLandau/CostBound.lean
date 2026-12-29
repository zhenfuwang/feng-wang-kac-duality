import KacLandau.SegmentIntegral

/-! # Pair cost bounded by single-particle dissipation -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

def costFactor (M N : ℝ) :=
  21888 * powerConst M N + 82944 * (M+1) * (∫ z, singular z)

theorem costFactor_nn {M N : ℝ} (h : 1 ≤ M) (k : 1 ≤ N) : 0 ≤ costFactor M N := by
  have z : 0 ≤ ∫ y, singular y := integral_nonneg fun _ => singular_nn _
  have m : 0 ≤ M := zero_le_one.trans h
  have v := zero_le_one.trans (powerConst_ge h k)
  unfold costFactor
  positivity

namespace Offset
variable (b : Offset) (γ : ℝ) {P : PDF Velocity}

theorem approx_meas (a : Profile P.val) : Measurable (b.approxCost γ P) := by
  have h (i j) := (b.H_rap i j a).cont.measurable
  have k (i) := (b.p_rap i a).cont.measurable
  have := P.meas
  unfold approxCost quotient pairOp contract dot relativeH gap
  fun_prop

theorem bulk_le (P : PDF Velocity) (z : Velocity × Velocity) :
    P z.1 * P z.2 * (pairPower γ (z.1-z.2) * (b.rate P z.1 + b.rate P z.2)) ≤
      bulk γ P (b.diss P) z + bulk γ P (b.diss P) z.swap := by
  have p := pairPower_nn γ (z.1-z.2)
  have h := mul_le_mul_of_nonneg_right (b.rate_diss P z.1) (mul_nonneg (P.nonneg z.2) p)
  have k := mul_le_mul_of_nonneg_right (b.rate_diss P z.2) (mul_nonneg (P.nonneg z.1) p)
  simp only [bulk,Prod.fst_swap,Prod.snd_swap]
  rw [← neg_sub z.1 z.2,pairPower_neg]
  linarith only [h,k]

variable {γ} {M N : ℝ} (s : Slice γ M N P) (a : Third P.val) (r : b.ε ≤ 1)
include s a r

theorem cost_le (z : Velocity × Velocity) :
    b.approxCost γ P z ≤
      10944 * (bulk γ P (b.diss P) z + bulk γ P (b.diss P) z.swap) +
      82944 * (M+1) * nearPair (b.diss P) z := by
  have m (x) : b.g P x ≤ M+1 := add_le_add (s.cap_all a.toProfile x) r
  have k := b.quotient_sq P z.1 z.2 s.lo
  refine (mul_le_mul_of_nonneg_left k (mul_nonneg (P.nonneg z.1) (P.nonneg z.2))).trans ?_
  have l := mul_le_mul_of_nonneg_left (b.gap_le z.1 z.2 a m) (localPow_nn (-4) (z.1-z.2))
  have e : localPow (-4) (z.1-z.2) * (288 * ‖z.1-z.2‖^2 * (M+1) * average (b.diss P) z.1 z.2) =
      288 * (M+1) * nearPair (b.diss P) z := by
    rw [nearPair,← localPower_cancel]
    ring
  rw [e] at l
  linarith only [l,b.bulk_le γ P z]

theorem cost_bound :
    Integrable (b.approxCost γ P) ∧
      (∫ z, b.approxCost γ P z) ≤ costFactor M N * b.amount γ P := by
  obtain ⟨i,h⟩ := s.bulk_int b a.toProfile
  obtain ⟨k,u⟩ := nearPair_bound (b.diss_rap a.toProfile) (b.diss_nn P)
  have j : Integrable (fun z : Velocity × Velocity => bulk γ P (b.diss P) z.swap) :=
    Integrable.swap (μ := volume) (ν := volume) i
  have e : (∫ z : Velocity × Velocity, bulk γ P (b.diss P) z.swap) = ∫ z, bulk γ P (b.diss P) z :=
    integral_prod_swap (μ := volume) (ν := volume) _
  have d := ((i.fun_add j).const_mul 10944).fun_add (k.const_mul (82944 * (M+1)))
  have p : Integrable (b.approxCost γ P) := d.mono_nonneg
    (b.approx_meas γ a.toProfile).aestronglyMeasurable (ae_of_all _ (b.approxCost_nn _ _))
    (ae_of_all _ (b.cost_le s a r))
  refine ⟨p,(integral_mono p d (b.cost_le s a r)).trans ?_⟩
  rw [integral_add ((i.fun_add j).const_mul _) (k.const_mul _),integral_const_mul,
    integral_const_mul,integral_add i j,e,costFactor]
  have l : (∫ v, b.diss P v) ≤ b.amount γ P :=
    integral_mono (b.diss_rap a.toProfile).integrable (b.full_rap γ a.toProfile).integrable
      (b.diss_le γ P)
  have q : 0 ≤ (∫ y, singular y) := integral_nonneg fun _ => singular_nn _
  have g : 0 ≤ M + 1 := by linarith only [s.one]
  linarith only [h,mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left l q)) g]

end Offset
end KacLandau
end
