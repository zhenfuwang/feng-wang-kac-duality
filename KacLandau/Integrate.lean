import KacLandau.Riccati

/-! # Integration up to the initial time -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

variable {T D C A I₀ : ℝ} {F V J : ℝ → ℝ}

theorem extend_Ioc (t : 0 < T) (n : ∀ x ∈ Ioc 0 T, 0 ≤ J x)
    (h : ∀ y ∈ Ioc 0 T, IntegrableOn J (Ioc y T) ∧ (∫ x in Ioc y T, J x) ≤ C) :
    IntegrableOn J (Ioc 0 T) ∧ (∫ x in Ioc 0 T, J x) ≤ C := by
  let a := fun i => shrink i * T
  have l : Tendsto a atTop (𝓝 0) := by simpa [a] using shrink_lim.mul_const T
  have p (i) : a i ∈ Ioc 0 T := ⟨mul_pos (shrink_pos _) t,mul_le_of_le_one_left t.le (shrink_le _)⟩
  have s (i) : Ioc (a i) T ⊆ Ioc 0 T := Ioc_subset_Ioc (p i).1.le le_rfl
  refine integral_limit_bound (u := fun i => (Ioc (a i) T).indicator J) ?_ ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually (gt_mem_nhds hx.1)] with i hi
    exact (indicator_of_mem (show x ∈ Ioc (a i) T from ⟨hi,hx.2⟩) _).symm
  · intro i
    rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict_of_subset (s i)]
    exact (h _ (p i)).1
  · intro i
    exact ae_of_all _ fun x => indicator_nonneg (fun y hy => n y (s i hy)) _
  · intro i
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right (s i)]
    exact (h _ (p i)).2

theorem integrated_decay (t : 0 < T) (d : 0 < D) (c : 0 ≤ C) (a : 0 < A)
    (b : 0 ≤ F T) (n : ∀ x ∈ Ioc 0 T, 0 ≤ J x)
    (j : ContinuousOn J (Ioc 0 T)) (f : ∀ x ∈ Ioc 0 T, HasDerivAt F (V x) x)
    (r : ∀ x ∈ Ioc 0 T, V x + D*J x ≤ C)
    (g : ∀ x ∈ Ioc 0 T, I₀ ≤ F x → (F x - I₀)^2 ≤ A*x*J x) :
    IntegrableOn J (Ioc 0 T) ∧ (∫ x in Ioc 0 T, J x) ≤ (I₀ + C*T)/D := by
  apply extend_Ioc t n
  intro y hy
  have sub : Icc y T ⊆ Ioc 0 T := fun _ h => ⟨hy.1.trans_le h.1,h.2⟩
  have k : IntegrableOn J (Icc y T) := (j.mono sub).integrableOn_Icc
  have q : F y ≤ I₀ + C*y :=
    riccati_trace hy.1 d c a (fun _ u => n _ ⟨u.1,u.2.trans hy.2⟩)
      (fun _ u => f _ ⟨u.1,u.2.trans hy.2⟩) (fun _ u => r _ ⟨u.1,u.2.trans hy.2⟩)
      (fun _ u => g _ ⟨u.1,u.2.trans hy.2⟩)
  have h (x) (hx : x ∈ Icc y T) :
      HasDerivAt (fun z => C*z - F z) (C - V x) x := by
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul C).fun_sub (f x (sub hx))
  have l := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := fun x => C - V x)
    (g := fun z => C*z - F z) hy.2 (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    (φ := fun x => D * J x) (k.const_mul D)
    (fun x hx => by linarith only [r x (sub (Ioo_subset_Icc_self hx))])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hy.2] at l
  refine ⟨k.mono_set Ioc_subset_Icc_self,(le_div_iff₀ d).mpr ?_⟩
  linarith only [b,q,l]

theorem Horizon.dissipation {γ M N : ℝ} {f : Curve} {a : ScalarField}
    (h : Horizon γ T M N f a) (t : 0 < T) (u : FiniteFisher γ (f 0)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (w : Window γ) (b : Offset),
      IntegrableOn (fun s => ∫ v, w.total b (f s) v) (Ioc 0 T) ∧
      (∫ s in Ioc 0 T, ∫ v, w.total b (f s) v) ≤ E := by
  obtain ⟨p,k⟩ := u
  obtain ⟨D,d,C,c,z⟩ := uniform_fisher γ h.one h.mom.one
  refine ⟨(information γ (f 0) p + C*T)/D,
    div_nonneg (add_nonneg (information_nn _ _ _) (mul_pos c t).le) d.le,fun w b => ?_⟩
  obtain ⟨A,hA,g⟩ := h.gap k w b
  refine integrated_decay (F := fun s => ∫ v, w.I b (f s) v)
    (V := fun s => ∫ v, w.W v * b.de (f s) (a s) v) t d c.le hA
    (integral_nonneg (w.I_nn _ _)) (fun _ _ => integral_nonneg (w.total_nn _ _))
    (fun _ e => ((h.ref.time_total b w).integral_cont e.1).continuousWithinAt)
    (fun _ e => h.ref.deriv_I b e.1 w) ?_ g
  exact fun s e => z w b _ _ (h.slice ⟨e.1.le,e.2⟩)
    (h.ref.third e.1) (h.ref.normal s e.1.le) (h.ref.dt_short e.1) (h.ref.equation _ e.1)

end KacLandau
end
