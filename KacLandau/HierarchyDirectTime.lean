import KacLandau.HierarchyDirectDensity

/-! # Local integrability on terminal time intervals -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense

variable {u : ℝ → Config n → ℝ} {ψ : Config n → ℝ} {η : ℝ → ℝ}

abbrev strip (n : ℕ) (r T : ℝ) :=
  (volume.restrict (Ioc r T)).prod (volume : Measure (Config n))

theorem mass (p : LocalField T u) (hr : 0 < r) :
    LocalMass (strip n r T) (Function.uncurry u) := by
  intro C h
  obtain ⟨b,z,_,c,_⟩ := exists_continuous_one_zero_of_isCompact h isClosed_empty (disjoint_empty C)
  have i := (p.on_compact _ b.continuous c).lp.integrable_mul
    ((b.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) c).comp_snd (times T))
  refine ⟨_,i.mono_measure (Measure.prod_mono (Measure.restrict_mono
    ((Ioc_subset_Ioc hr.le le_rfl).trans Ioc_subset_Icc_self) le_rfl) le_rfl),fun x hx => ?_⟩
  have d : b x.2 = 1 := z hx
  simp [Function.uncurry,d]

theorem apply_eq (p : LocalField T u) (hr : 0 < r)
    (d : Continuous ψ) (c : HasCompactSupport ψ) :
    IntegrableOn (fun t => ∫ x, u t x * ψ x) (Ioc r T) ∧
    applyTest (strip n r T) (Function.uncurry u) ψ =
      ∫ t in Ioc r T, ∫ x, u t x * ψ x := by
  have i := (mass p hr).int d c
  exact ⟨i.integral_prod_left,integral_prod _ i⟩

theorem multiplier (p : Positive f a) (hr : r ∈ Ioo 0 T) (m : Rows.Joint u)
    (b : MemLp (lift f u) 2 (space n T)) (i : AEStronglyMeasurable η (times T))
    {C : ℝ} (c : ∀ᵐ t ∂times T, ‖η t‖ ≤ C) :
    ∃ U, LocalField T U ∧ ∀ᵐ t ∂volume.restrict (Ioc r T), ∀ x, U t x = η t * u t x := by
  let α := (Ioc r T ∩ {t | ‖i.mk η t‖ ≤ C}).indicator (i.mk η)
  have j : Measurable α := i.measurable_mk.indicator (measurableSet_Ioc.inter
    (measurableSet_le i.measurable_mk.norm measurable_const))
  have d (t) : ‖α t‖ ≤ |C| := by
    by_cases y : t ∈ Ioc r T ∩ {t | ‖i.mk η t‖ ≤ C}
    · rw [show α t = i.mk η t from indicator_of_mem y _]
      exact le_trans y.2 (le_abs_self _)
    simp only [α,indicator_of_notMem y,norm_zero,abs_nonneg]
  obtain ⟨U,q,w,_⟩ := localize_weight p hr.1 m b j d (fun _ l =>
    indicator_of_notMem (fun x => l.not_gt x.1.1) _)
  refine ⟨U,q,?_⟩
  have sub : Ioc r T ⊆ Icc 0 T := (Ioc_subset_Ioc hr.1.le le_rfl).trans Ioc_subset_Icc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset sub (w.and (c.and i.ae_eq_mk))] with t l h x
  have y : t ∈ Ioc r T ∩ {t | ‖i.mk η t‖ ≤ C} := ⟨l,by change ‖i.mk η t‖ ≤ C; rw [← h.2.2]; exact h.2.1⟩
  rw [h.1,show α t = i.mk η t from indicator_of_mem y _,h.2.2]

theorem weight (p : LocalField T u) (r : ℝ) :
    LocalField T (fun t x => (t-r) * u t x) :=
  continuous_local p (v := fun t _ => t-r) (by unfold Function.uncurry; fun_prop)

theorem weighted (p : LocalField T u) (hr : 0 < r) (d : Continuous ψ)
    (c : HasCompactSupport ψ) :
    IntegrableOn (fun t => (t-r) * ∫ x, u t x * ψ x) (Ioc r T) ∧
    applyTest (strip n r T) (Function.uncurry fun t x => (t-r) * u t x) ψ =
      ∫ t in Ioc r T, (t-r) * ∫ x, u t x * ψ x := by
  have q := apply_eq (weight p r) hr d c
  simpa only [mul_assoc,integral_const_mul] using q

end Dense

end KacLandau.Hierarchy.Exchange.Physical
end
