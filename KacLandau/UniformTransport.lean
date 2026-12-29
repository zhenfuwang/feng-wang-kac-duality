import KacLandau.Tangent
import KacLandau.Transport

/-! # A Wasserstein estimate uniform over moment-bounded reference densities -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {γ M N : ℝ} {f : PDF Velocity} {k : ℕ}

theorem kinetic_sq (v : Velocity) : kinetic v ^ 2 ≤ br 4 v := by
  rw [show (4:ℝ) = 2*2 by norm_num,← br_sq,br_two]
  exact pow_le_pow_left₀ (kinetic_nn v) (le_add_of_nonneg_left zero_le_one) _

theorem Slice.fourth (s : Slice γ M N f) :
    Integrable (fun v => kinetic v ^ 2) f.prob ∧ (∫ v, kinetic v ^ 2 ∂f.prob) ≤ N := by
  have b : 4 ≤ momentOrder γ := by linarith [momentOrder_ge γ]
  have i := (s.lower_int b).mono_nonneg (kinetic_cont.pow 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ kinetic_sq)
  exact ⟨i,(integral_mono i (s.lower_int b) kinetic_sq).trans (s.lower_le b)⟩

theorem Slice.tensor_fourth (s : Slice γ M N f) (k : ℕ) :
    Integrable (fun x : Config k => energy x ^ 2) (f.tensor k).prob ∧
      (∫ x : Config k, energy x ^ 2 ∂(f.tensor k).prob) ≤ k^2 * N := by
  rw [PDF.prob_tensor]
  have b (x : Config k) :
      energy x ^ 2 ≤ (k:ℝ) * ∑ i, kinetic (x i) ^ 2 := by
    simpa [energy,total] using sum_mul_sq_le_sq_mul_sq univ
      (fun _ : Fin k => (1:ℝ)) (fun i => kinetic (x i))
  have i (j : Fin k) (_ : j ∈ univ) := (mp_eval f.prob j).integrable_comp_of_integrable s.fourth.1
  have u := (integrable_finsetSum univ i).const_mul (k:ℝ)
  have z := u.mono_nonneg (energy_cont.pow 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ b)
  refine ⟨z,(integral_mono z u b).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum univ i]
  have e (j : Fin k) :
      (∫ x : Config k, kinetic (x j) ^ 2 ∂law k f.prob) = ∫ v, kinetic v ^ 2 ∂f.prob :=
    mp_int (mp_eval f.prob j) s.fourth.1
  simp only [law] at e
  simp only [Function.comp_apply,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left s.fourth.2 (sq_nonneg _)

theorem PDF.remainder_sq {X : Type*} [MeasureSpace X] (P Q : PDF X) {g : X → ℝ}
    (mg : Measurable g) (i : Integrable (fun x => g x ^ 2) Q.prob) :
    (∫ x, (Q x - min (P x) (Q x)) * g x)^2 ≤ P.dist₁ Q * ∫ x, g x ^ 2 ∂Q.prob := by
  let h := fun x => Q x - min (P x) (Q x)
  have p (x) : 0 ≤ h x := sub_nonneg.mpr (min_le_right _ _)
  have m : Measurable h := Q.meas.sub (P.meas.min Q.meas)
  have l (x) : h x ≤ |P x - Q x| := by
    unfold h
    rcases le_total (P x) (Q x) with a|a
    · rw [min_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]; ring_nf; exact le_rfl
    rw [min_eq_right a,sub_self]; exact abs_nonneg _
  have b := (P.int.sub' Q.int).abs
  have j := b.mono_nonneg m.aestronglyMeasurable (ae_of_all _ p) (ae_of_all _ l)
  have v (x) : h x * g x ^ 2 ≤ Q x * g x ^ 2 :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (le_min (P.nonneg _) (Q.nonneg _))) (sq_nonneg _)
  have w := Q.expect_int.mp i
  have y := w.mono_nonneg (m.mul (mg.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (p x) (sq_nonneg _)) (ae_of_all _ v)
  have a : Integrable (fun x => (√(h x))^2) := by simpa only [Real.sq_sqrt (p _)] using j
  have d : Integrable (fun x => (√(h x) * g x)^2) := by
    simp only [mul_pow,Real.sq_sqrt (p _)]
    exact y
  have eq (x) : √(h x) * (√(h x) * g x) = h x * g x := by
    rw [← mul_assoc,← sq,Real.sq_sqrt (p _)]
  have z := integral_sq_cs a d (integrable_mul_sq m.sqrt.aestronglyMeasurable
    (m.sqrt.mul mg).aestronglyMeasurable a d)
  simp only [eq,mul_pow,Real.sq_sqrt (p _)] at z
  rw [Q.expect]
  exact z.trans (mul_le_mul (integral_mono j b l) (integral_mono y w v)
    (integral_nonneg fun x => mul_nonneg (p x) (sq_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _))

/-- A quantitative estimate in terms of the marginal L¹ error.
It only requires the fourth moment on the product side. -/
theorem Slice.wasserstein_le {P : PDF (Config k)} (s : Slice γ M N f) (e : NormalEnergy f)
    (p : NormalSystem P) :
    wasserstein₂ P (f.tensor k) ≤ √(4 * √(P.dist₁ (f.tensor k) * (k^2 * N))) := by
  have q := e.tensor k
  refine (P.transport_le (f.tensor k) (c := sqCost) (by unfold sqCost; fun_prop)
    (fun z => sum_nonneg fun i _ => sq_nonneg _) (fun x => by simp [sqCost])
    sqCost_le p.energy_int q.energy_int (p.energy_eq.trans q.energy_eq.symm)).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by norm_num)))
  exact (P.remainder_sq _ energy_cont.measurable (s.tensor_fourth _).1).trans
    (mul_le_mul_of_nonneg_left (s.tensor_fourth _).2 (integral_nonneg fun _ => abs_nonneg _))

theorem array_transport {P : ∀ n, PDF (Config n)} {f : ℕ → PDF Velocity}
    (s : ∀ n, Slice γ M N (f n)) (q : ∀ n, NormalEnergy (f n))
    (p : ∀ n, NormalSystem (P n))
    (a : Tendsto (fun n => ((P n).marginal (f n) k).dist₁ ((f n).tensor k)) atTop (𝓝 0)) :
    Tendsto (fun n => wasserstein₂ ((P n).marginal (f n) k) ((f n).tensor k)) atTop (𝓝 0) := by
  have b := (((a.mul_const ((k:ℝ)^2 * N)).sqrt).const_mul 4).sqrt
  rw [zero_mul,Real.sqrt_zero,mul_zero,Real.sqrt_zero] at b
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ b
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (s n).wasserstein_le (q n) ((p n).first _ hn)

end KacLandau
end
