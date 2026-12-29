import KacLandau.Horizon

/-! # A scalar initial-trace argument with a logarithmically divergent rate -/

noncomputable section
open Set
namespace KacLandau

variable {T D C A I₀ : ℝ} {F V J : ℝ → ℝ}

/-- A positive excess at any time would force the reciprocal excess to have
derivative at least D/(A t) all the way down to t=0. -/
theorem riccati_trace (t : 0 < T) (d : 0 < D) (c : 0 ≤ C) (a : 0 < A)
    (n : ∀ x ∈ Ioc 0 T, 0 ≤ J x)
    (f : ∀ x ∈ Ioc 0 T, HasDerivAt F (V x) x)
    (r : ∀ x ∈ Ioc 0 T, V x + D*J x ≤ C)
    (g : ∀ x ∈ Ioc 0 T, I₀ ≤ F x → (F x - I₀)^2 ≤ A*x*J x) :
    F T ≤ I₀ + C*T := by
  let y := fun x => F x - I₀ - C*x
  have h (x) (e : x ∈ Ioc 0 T) : HasDerivAt y (V x-C) x := by
    simpa using ((f x e).sub_const I₀).fun_sub ((hasDerivAt_id' x).const_mul C)
  have m : AntitoneOn y (Ioc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x e => (h x e).continuousAt.continuousWithinAt)
      (fun x e => (h x (interior_subset e)).differentiableAt.differentiableWithinAt) ?_
    intro x e
    have p := interior_subset e
    rw [(h x p).deriv]
    linarith only [r x p,mul_nonneg d.le (n x p)]
  by_contra! b
  have pos (x) (e : x ∈ Ioc 0 T) : 0 < y x :=
    lt_of_lt_of_le (show 0 < y T by unfold y; linarith only [b]) (m e ⟨t,le_rfl⟩ e.2)
  let z := fun x => A*(y x)⁻¹ - D*Real.log x
  have dz (x) (e : x ∈ Ioc 0 T) :
      HasDerivAt z (A * (-(V x-C) / y x ^ 2) - D * x⁻¹) x :=
    (((h x e).inv (pos x e).ne').const_mul A).fun_sub
      ((Real.hasDerivAt_log e.1.ne').const_mul D)
  have mono : MonotoneOn z (Ioc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun x e => (dz x e).continuousAt.continuousWithinAt)
      (fun x e => (dz x (interior_subset e)).differentiableAt.differentiableWithinAt) ?_
    intro x e
    have p : x ∈ Ioc 0 T := interior_subset e
    have q := pos x p
    have l : y x ≤ F x - I₀ := sub_le_self _ (mul_nonneg c p.1.le)
    have k := ((sq_le_sq₀ q.le (q.le.trans l)).mpr l).trans (g x p (sub_nonneg.mp (q.le.trans l)))
    rw [(dz x p).deriv,sub_nonneg,← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos q),
      ← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ p.1]
    linarith only [mul_le_mul_of_nonneg_left k d.le,
      mul_le_mul_of_nonneg_left (r x p) (mul_pos a p.1).le]
  let x := min T (Real.exp (-(z T + 1) / D))
  have hx : x ∈ Ioc 0 T := ⟨lt_min t (Real.exp_pos _),min_le_left _ _⟩
  have l := Real.log_le_log hx.1 (min_le_right T (Real.exp (-(z T + 1)/D)))
  rw [Real.log_exp,le_div_iff₀ d] at l
  have k := mono hx ⟨t,le_rfl⟩ hx.2
  change A * (y x)⁻¹ - D * Real.log x ≤ z T at k
  linarith only [l,k,mul_pos a (inv_pos.mpr (pos x hx))]

end KacLandau
end
