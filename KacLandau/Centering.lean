import KacLandau.Defect

/-! # Centering the collision defect by the one-particle equation -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

section Probability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {Q : X × X → ℝ} {u : X → ℝ}

theorem square_projection
    (q : Integrable Q (μ.prod μ)) (q₂ : Integrable (fun z => Q z ^ 2) (μ.prod μ))
    (h : ∀ᵐ x ∂μ, ∫ y, Q (x,y) ∂μ = u x) :
    Integrable (fun x => u x ^ 2) μ ∧
      (∫ x, u x ^ 2 ∂μ) ≤ ∫ z, Q z ^ 2 ∂μ.prod μ := by
  have hu := q.integral_prod_left.congr h
  have b : ∀ᵐ x ∂μ, u x ^ 2 ≤ ∫ y, Q (x,y) ^ 2 ∂μ := by
    filter_upwards [h,q.prod_right_ae,q₂.prod_right_ae] with x hx i j
    rw [← hx,← sq_abs,← Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
    exact abs_integral_le_integral_abs.trans (integral_abs_le_sqrt i j)
  have i : Integrable (fun x => u x ^ 2) μ :=
    q₂.integral_prod_left.mono' (hu.aemeasurable.pow_const 2).aestronglyMeasurable
      (b.mono fun x hx => by simpa [Real.norm_eq_abs] using hx)
  exact ⟨i,(integral_mono_ae i q₂.integral_prod_left b).trans_eq (integral_prod _ q₂).symm⟩

theorem control_projection
    (s : ∀ x y, Q (x,y) = Q (y,x))
    (q : Integrable Q (μ.prod μ)) (q₂ : Integrable (fun z => Q z ^ 2) (μ.prod μ))
    (h : ∀ᵐ x ∂μ, ∫ y, Q (x,y) ∂μ = u x) (m : ∫ x, u x ∂μ = 0) :
    Control μ (centeredKernel Q u) u (1 + 49 * (∫ z, Q z ^ 2 ∂μ.prod μ)) := by
  have j := q.integral_prod_left.congr h
  obtain ⟨k,b⟩ := square_projection q q₂ h
  have i : Integrable (centeredKernel Q u) (μ.prod μ) :=
    (((j.comp_fst μ).add (j.comp_snd μ)).sub q).div_const 2
  have g := ((k.comp_fst μ).add (k.comp_snd μ)).add q₂
  have e (z : X × X) : centeredKernel Q u z ^ 2 ≤ u z.1 ^ 2 + u z.2 ^ 2 + Q z ^ 2 := by
    unfold centeredKernel
    nlinarith [sq_nonneg (u z.1 - u z.2),sq_nonneg (u z.1 + u z.2 + Q z),
      sq_nonneg (Q z)]
  have r : Integrable (fun z => centeredKernel Q u z ^ 2) (μ.prod μ) := by
    refine g.mono' (i.aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact e z
  refine ⟨⟨?_,i,r,?_⟩,j,k,m,?_⟩
  · intro x y
    simp only [centeredKernel,s x y,add_comm]
  · filter_upwards [q.prod_right_ae,h] with x ix hx
    simp only [centeredKernel]
    erw [integral_div,integral_sub ((integrable_const (u x)).add j) ix,
      integral_add (integrable_const _) j,hx,m]
    simp
  · have t := integral_mono r g e
    erw [integral_add ((k.comp_fst μ).add (k.comp_snd μ)) q₂,
      integral_add (k.comp_fst μ) (k.comp_snd μ),
      mp_int measurePreserving_fst k,mp_int measurePreserving_snd k] at t
    linarith

end Probability

variable {γ : ℝ} {P : PDF Velocity} {a : Velocity → ℝ}

theorem marginal_ratio (c : SupportedPair γ P)
    (m : ∀ v, ∫ w, raw γ P.val v w = a v) :
    ∀ᵐ v ∂P.prob, ∫ w, ratio γ P (v,w) ∂P.prob = score P a v := by
  filter_upwards [P.prob_pos,P.ac.ae_le (Measure.ae_ae_of_ae_prod c)] with v hv h
  rw [P.expect,score,← m,← integral_div]
  refine integral_congr_ae (h.mono fun w hw => ?_)
  rw [eq_div_iff hv.ne',← hw]
  ring

def costPair (γ : ℝ) (P : PDF Velocity) (z : Velocity × Velocity) :=
  (P z.1 * P z.2) * (ratio γ P z) ^ 2

def cost (γ : ℝ) (P : PDF Velocity) := ∫ z, costPair γ P z

theorem collision_control (m : ∀ v, ∫ w, raw γ P.val v w = a v)
    (a₀ : ∫ v, a v = 0) (b : ∀ᵐ v, P v * score P a v = a v)
    (c : SupportedPair γ P) (r : Measurable (ratio γ P))
    (i : Integrable (costPair γ P)) :
    Control P.prob (collisionKernel γ P a) (score P a) (1 + 49 * cost γ P) := by
  have j : Integrable (fun z => ratio γ P z ^ 2) (P.prob.prod P.prob) :=
    P.expect_pair_int.mpr i
  have k := (memLp_two_iff_integrable_sq (μ := P.prob.prod P.prob)
    r.aestronglyMeasurable).mpr j
  have eq : cost γ P = ∫ z, ratio γ P z ^ 2 ∂P.prob.prod P.prob :=
    (P.expect_pair _).symm
  rw [eq]
  refine control_projection ?_ (k.integrable (by norm_num)) j (marginal_ratio c m) ?_
  · intro v w
    simp only [ratio,raw_symm γ _ v w,mul_comm (P v)]
  rw [P.expect,integral_congr_ae b,a₀]

end KacLandau
end
