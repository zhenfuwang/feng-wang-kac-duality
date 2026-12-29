import KacLandau.HierarchyPatchSeparation

/-! # Extension of the terminal tests by Hilbert space duality

A bounded family has a weak limit along each refining ultrafilter.
It suffices to separate these limits by the localized product tests.
This argument allows a different exceptional null set for each test.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge

private theorem weak_cluster {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {U : ℝ → H} {C : ℝ} {l : Ultrafilter ℝ}
    (h : ∀ᶠ t in (l : Filter ℝ), ‖U t‖ ≤ C) :
    ∃ w : H, ∀ g : H, Tendsto (fun t => ⟪U t,g⟫) l (𝓝 ⟪w,g⟫) := by
  let A (x : H) := limUnder (l : Filter ℝ) (fun t => ⟪U t,x⟫)
  have b (x : H) : ∀ᶠ t in (l : Filter ℝ), |⟪U t,x⟫| ≤ C * ‖x‖ := by
    filter_upwards [h] with t ht
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have d (x : H) : Tendsto (fun t => ⟪U t,x⟫) l (𝓝 (A x)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨y,_,hy⟩ := (isCompact_Icc (a := -(C*‖x‖)) (b := C*‖x‖)).ultrafilter_le_nhds'
      (l.map (fun t => ⟪U t,x⟫)) ((b x).mono fun _ hx => abs_le.mp hx)
    exact ⟨y,hy⟩
  let L : H →ₗ[ℝ] ℝ := {
    toFun := A
    map_add' x y := tendsto_nhds_unique (d _) (((d x).add (d y)).congr fun _ =>
      (inner_add_right _ _ _).symm)
    map_smul' c x := tendsto_nhds_unique (d _) (((d x).const_mul c).congr fun _ =>
      (real_inner_smul_right _ _ _).symm) }
  let R := L.mkContinuous C (fun x => (Real.norm_eq_abs _).le.trans
    (le_of_tendsto (d x).abs (b x)))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm R,fun g => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  exact d g

variable {n : ℕ} {C : ℝ} {l : Filter ℝ} {V : ℝ → Config n → ℝ} {g : Config n → ℝ}

theorem weak_zero_of_separation
    (b : ∀ᶠ t in l, MemLp (V t) 2 ∧ (∫ x, V t x ^ 2) ≤ C^2)
    (hg : MemLp g 2)
    (h : ∀ w : Config n → ℝ, Measurable w → MemLp w 2 →
      (∀ u : Config n → ℝ, MemLp u 2 →
        Tendsto (fun t => ∫ x, V t x * u x) l (𝓝 0) → (∫ x, w x * u x) = 0) →
      (∫ x, w x * g x) = 0) :
    Tendsto (fun t => ∫ x, V t x * g x) l (𝓝 0) := by
  classical
  let U (t) : Lp ℝ 2 (volume : Measure (Config n)) :=
    if m : MemLp (V t) 2 then m.toLp (V t) else 0
  have d : ∀ᶠ t in l, ‖U t‖ ≤ √(C^2) := by
    filter_upwards [b] with t ht
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,show U t = ht.1.toLp (V t) by simp [U,ht.1],l2_prod]
    simpa only [sq] using ht.2
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun a ha => ?_
  obtain ⟨w,m⟩ := weak_cluster (l := a) (d.filter_mono ha)
  have e (u : Config n → ℝ) (i : MemLp u 2) :
      Tendsto (fun t => ∫ x, V t x * u x) a (𝓝 (∫ x, w x * u x)) := by
    have eq : ⟪w,i.toLp u⟫ = ∫ x, w x * u x := by
      rw [L2.inner_def]
      exact integral_congr_ae (i.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx])
    rw [← eq]
    refine (m _).congr' ?_
    filter_upwards [b.filter_mono ha] with t ht
    rw [show U t = ht.1.toLp (V t) by simp [U,ht.1],l2_prod]
  have z := h w (Lp.stronglyMeasurable _).measurable (Lp.memLp _)
    (fun u i p => tendsto_nhds_unique (e u i) (p.mono_left ha))
  exact z ▸ e g hg

end KacLandau.Hierarchy.Bridge
end
