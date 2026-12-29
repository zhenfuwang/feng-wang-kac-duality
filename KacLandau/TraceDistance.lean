import KacLandau.TraceEnergy

/-! # Recovering L¹ from a local quadratic error and the energy bound -/

noncomputable section
open MeasureTheory
namespace KacLandau.TraceEnergy

variable {M δ : ℝ} {P Q : PDF Velocity}

def W (P Q : PDF Velocity) := ∫ v, decay v * (P v - Q v)^2

theorem decay_br (v : Velocity) : br (-4) v = decay v := by
  rw [br_neg,show (4:ℝ) = 2*2 by norm_num,← br_sq,br_two,decay,one_div]

theorem probe_int (P : PDF Velocity) : Integrable (probe P) := by
  apply P.int.bdd_mul (c := 1) (br_cont _).aestronglyMeasurable
  exact ae_of_all _ fun v => by rw [decay_br,Real.norm_of_nonneg (decay_pos _).le]; exact decay_le _

theorem cap_prod (m : ∀ᵐ v, P v ≤ M) {g : Velocity → ℝ} (i : Integrable g) :
    Integrable (fun v => P v * g v) :=
  i.bdd_mul (c := M) P.meas.aestronglyMeasurable (m.mono fun _ hv =>
    (Real.norm_of_nonneg (P.nonneg _)).le.trans hv)

theorem W_int (p : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) :
    Integrable (fun v => decay v * (P v - Q v)^2) :=
  (sqDistance_est p q).1.bdd_mul (c := 1) decay_cont.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (decay_pos _).le).le.trans (decay_le x))

theorem W_eq (p : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) :
    W P Q = J P P - J Q P + (J Q Q - J P Q) := by
  let A (U V : PDF Velocity) (x : Velocity) := U x * probe V x
  have eq : (fun v => decay v * (P v - Q v)^2) =
      fun v => (A P P v - A Q P v) + (A Q Q v - A P Q v) := by
    funext v
    simp only [A,probe,decay_br]
    ring
  rw [W,eq,integral_add ((cap_prod p (probe_int P)).sub' (cap_prod q (probe_int P)))
    ((cap_prod q (probe_int Q)).sub' (cap_prod p (probe_int Q))),
    integral_sub (cap_prod p (probe_int P)) (cap_prod q (probe_int P)),
    integral_sub (cap_prod q (probe_int Q)) (cap_prod p (probe_int Q))]
  simp only [J,PDF.expect]

theorem W_le (p : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) : W P Q ≤ sqDistance P Q :=
  integral_mono (W_int p q) (sqDistance_est p q).1 fun v =>
    mul_le_of_le_one_left (sq_nonneg _) (decay_le v)

theorem R_diff (p : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) :
    R P - R Q = sqDistance P Q + 2 * ((∫ v, Q v ∂P.prob) - R Q) := by
  have e : (fun x => (P x - Q x)^2) =
      fun x => P x * P x - 2 * (P x * Q x) + Q x * Q x := by
    funext x
    ring
  rw [R,R,sqDistance,e,integral_add ((cap_prod p P.int).sub' ((cap_prod p Q.int).const_mul _))
    (cap_prod q Q.int),integral_sub (cap_prod p P.int) ((cap_prod p Q.int).const_mul _),
    integral_const_mul,P.expect]
  ring

theorem weighted_point (d : 0 < δ) (P Q : PDF Velocity) (v : Velocity) :
    |P v - Q v| ≤ δ * (P v * size v + Q v * size v + decay v) +
      (δ^5)⁻¹ * (decay v * (P v - Q v)^2) := by
  have j := size_pos v
  have k := decay_pos v
  have a := P.nonneg v
  have b := Q.nonneg v
  rcases le_total 1 (δ * size v) with h|h
  · have y := le_mul_of_one_le_right (add_nonneg a b) h
    exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |P v - Q v| ≤ P v + Q v).trans
      (y.trans (by linarith only [mul_nonneg d.le k.le,show
        0 ≤ (δ^5)⁻¹ * (decay v * (P v - Q v)^2) by positivity]))
  have w : δ^2 ≤ decay v := by
    rw [decay,le_div_iff₀ (by positivity),← mul_pow]
    simpa using pow_le_pow_left₀ (by positivity) h 2
  have m : 1 ≤ (δ^2)⁻¹ * decay v := (le_inv_mul_iff₀ (by positivity)).mpr (by simpa)
  have u := le_mul_of_one_le_left (abs_nonneg (P v - Q v)) m
  have y : |P v - Q v| ≤ δ^3 + (δ^3)⁻¹ * (P v - Q v)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < δ^3 by positivity)
    rw [mul_add,← mul_assoc, mul_inv_cancel₀ (by positivity)]
    nlinarith only [sq_abs (P v - Q v),sq_nonneg (δ^3 - |P v - Q v|),sq_nonneg (δ^3),
      sq_nonneg (P v - Q v)]
  refine u.trans ((mul_le_mul_of_nonneg_left y (by positivity)).trans ?_)
  have f : (δ^2)⁻¹ * decay v * (δ^3 + (δ^3)⁻¹ * (P v - Q v)^2) =
      δ * decay v + (δ^5)⁻¹ * (decay v * (P v - Q v)^2) := by field_simp
  rw [f]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem weighted_lOne (d : 0 < δ) (e : NormalEnergy P) (y : NormalEnergy Q)
    (p : ∀ᵐ v, P v ≤ M) (q : ∀ᵐ v, Q v ≤ M) :
    lOne (P.val - Q.val) ≤ (8 + ∫ v, decay v) * δ + (δ^5)⁻¹ * W P Q := by
  have a := P.expect_int.mp e.size_int
  have b := Q.expect_int.mp y.size_int
  have c := (a.fun_add b).fun_add decay_int
  have k := (W_int p q).const_mul (δ ^ 5)⁻¹
  refine (integral_mono (P.int.sub' Q.int).abs ((c.const_mul δ).fun_add k)
    (weighted_point d P Q)).trans_eq ?_
  rw [integral_add (c.const_mul _) k,integral_const_mul,integral_const_mul,
    integral_add (a.fun_add b) decay_int,integral_add a b,← P.expect,← Q.expect,
    e.size_eq,y.size_eq,W]
  ring

end KacLandau.TraceEnergy
end
