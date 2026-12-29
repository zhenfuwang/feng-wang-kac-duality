import KacLandau.EntropyDual
import KacLandau.Forward

/-! # Lower semicontinuity of entropy along the regularization -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {M : ℝ} {P Q : PDF (Config n)}

theorem energy_gaussian (n : ℕ) : Integrable (fun x : Config n => exp (-energy x)) := by
  simpa only [one_mul, energy] using (PDF.tensor_exp (gaussian_int 1 one_pos) le_rfl n).1

theorem entropy_minorant (b : ∀ᵐ x, P x ≤ M) (hm : 1 ≤ M)
    (e : Integrable energy P.prob) (q : ∀ x, Q x ≤ M) (k : ℕ) :
    (∫ x, entropyTest Q k x ∂P.prob) - (∫ x, energy x ∂P.prob) + 1 -
      (∫ x, exp (entropyTest Q k x - energy x)) ≤ P.entropy := by
  obtain ⟨w⟩ := Scheme.Start.exists_of_cap (P := P) (zero_lt_one.trans_le hm) b
  have m := w.expect_int (entropyTest_int Q hm q k)
  have r := P.expect_int.mp (m.sub e)
  have g : Integrable (fun x => exp (entropyTest Q k x - energy x)) := by
    refine (Q.int.add (energy_gaussian n)).mono'
      ((entropyTest_meas Q k).sub energy_cont.measurable).exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (exp_pos _).le).le.trans (penalty_bound Q k x)
  have y := integral_mono ((r.add P.int).sub g)
    (P.expect_int.mp (P.log_int hm b energy_nn e (energy_gaussian n)))
    (fun x => tangent_entropy (P.nonneg x))
  rw [integral_sub' (r.add P.int) g,integral_add' r P.int,P.mass] at y
  rw [← integral_sub m e, P.expect]
  exact y

/-- Lower semicontinuity in the form of eventual strict lower bounds.
It applies to subnets as well as to sequences. The convergence hypothesis
requires only tests integrable against Lebesgue measure. -/
theorem entropy_lower {ι : Type*} {l : Filter ι} {p : ι → PDF (Config n)}
    (hm : 1 ≤ M) (b : ∀ m, ∀ᵐ x, p m x ≤ M) (q : ∀ x, Q x ≤ M)
    (ei : ∀ m, Integrable energy (p m).prob) (ej : Integrable energy Q.prob)
    (w : ∀ g : Config n → ℝ, Integrable g →
      Tendsto (fun m => ∫ x, g x ∂(p m).prob) l (𝓝 (∫ x, g x ∂Q.prob)))
    (e : Tendsto (fun m => ∫ x, energy x ∂(p m).prob) l (𝓝 (∫ x, energy x ∂Q.prob)))
    {s : ℝ} (hs : s < Q.entropy) :
    ∀ᶠ m in l, s < (p m).entropy := by
  have u := entropyTest_limit Q (Q.log_int hm (ae_of_all _ q) energy_nn ej
    (energy_gaussian n)) ej
  have v := (((u.sub_const (∫ x, energy x ∂Q.prob)).add_const 1).sub
    (penalty_limit Q (energy_gaussian n)))
  rw [add_sub_cancel_right,add_sub_cancel_right] at v
  obtain ⟨k,hk⟩ := (v.eventually (lt_mem_nhds hs)).exists
  have a := (((w _ (entropyTest_int Q hm q k)).sub e).add_const 1).sub_const
    (∫ x, exp (entropyTest Q k x - energy x))
  exact (a.eventually (lt_mem_nhds hk)).mono fun m h =>
    h.trans_le (entropy_minorant (b m) hm (ei m) q k)

end KacLandau.Barrier
end
