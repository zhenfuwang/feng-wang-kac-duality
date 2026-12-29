import KacLandau.EntropyBalanceChain

/-!
# Measurability and integration on compact cylinders

State the regularity of the classical positive probability laws explicitly.
For measurability of spatial derivatives it suffices to have joint continuity
of the densities, by extending time with constant values at both endpoints.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

structure Flow {n : ℕ} (γ ε : ℝ) (χ : ℝ → ℝ) (T : ℝ) (F : ℝ → PDF (Config n)) : Prop where
  cut : Cut χ
  heat_pos : 0 < ε
  pde : ClassicalSolution γ ε χ T (fun s => (F s).val)
  rhs : ContinuousOn (fun z : ℝ × Config n =>
    regularized γ ε χ n (F z.1).val z.2) (Icc 0 T ×ˢ univ)
  pos : ∀ s ∈ Icc 0 T, ∀ x, 0 < F s x
  moment : Integrable energy (F 0).prob

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}

def cylinder (n : ℕ) (t : ℝ) : Measure (ℝ × Config n) :=
  (volume.restrict (Ioc 0 t)).prod volume

theorem cylinder_eq (n : ℕ) (t : ℝ) :
    cylinder n t = (volume.prod volume).restrict (Ioc 0 t ×ˢ univ) := by
  rw [← Measure.prod_restrict,Measure.restrict_univ,cylinder]

theorem cylinder_mem (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂cylinder n t, z.1 ∈ Icc 0 T := by
  rw [cylinder_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  exact ⟨hz.1.1.le,hz.1.2.trans ht.2⟩

theorem on_cylinder {u : ℝ × Config n → ℝ} (ht : t ∈ Icc 0 T)
    (h : ContinuousOn u (Icc 0 T ×ˢ univ)) : AEStronglyMeasurable u (cylinder n t) := by
  rw [cylinder_eq]
  exact (h.mono (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    (Subset.refl _))).aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)

theorem compact_int {u : ℝ × Config n → ℝ} {φ : Config n → ℝ} (ht : t ∈ Icc 0 T)
    (h : ContinuousOn u (Icc 0 T ×ˢ univ)) (c : Continuous φ) (k : HasCompactSupport φ) :
    Integrable (fun z => φ z.2 * u z) (cylinder n t) := by
  let v (z : ℝ × Config n) := φ z.2 * u z
  have hc : ContinuousOn v (Icc 0 T ×ˢ univ) :=
    (c.comp continuous_snd).continuousOn.mul h
  have i : IntegrableOn v (Ioc 0 t ×ˢ tsupport φ) (volume.prod volume) :=
    (ContinuousOn.integrableOn_compact (isCompact_Icc.prod k.isCompact)
      (hc.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))).mono_set
        (Set.prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (Subset.refl _))
  rw [cylinder_eq]
  have j : IntegrableOn v (Ioc 0 t ×ˢ tsupport φ)
      ((volume.prod volume).restrict (Ioc 0 t ×ˢ univ)) :=
    i.mono_measure Measure.restrict_le_self
  apply (j.integrable_indicator (measurableSet_Ioc.prod (isClosed_tsupport φ).measurableSet)).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  by_cases hx : z.2 ∈ tsupport φ
  · exact indicator_of_mem (show z ∈ Ioc 0 t ×ˢ tsupport φ from ⟨hz.1,hx⟩) v
  rw [indicator_of_notMem (fun e => hx e.2),image_eq_zero_of_notMem_tsupport hx,zero_mul]

namespace Flow

variable (a : Flow γ ε χ T F)
include a

theorem density_cont : ContinuousOn (fun z : ℝ × Config n => density (F z.1).val z.2)
    (Icc 0 T ×ˢ univ) :=
  a.pde.cont.mul (a.pde.cont.log (fun _ hz => (a.pos _ hz.1 _).ne'))

theorem derivative_meas (ht : t ∈ Icc 0 T) (v : Config n → Config n) (c : Continuous v) :
    AEStronglyMeasurable (fun z => fderiv ℝ (F z.1).val z.2 (v z.2)) (cylinder n t) := by
  let g (s : ℝ) := (F (max 0 (min s T))).val
  have e : Continuous (Function.uncurry g) :=
    a.pde.cont.comp_continuous (f := fun z : ℝ × Config n => (max 0 (min z.1 T),z.2))
      (by fun_prop) (fun z => ⟨⟨le_max_left _ _,max_le (ht.1.trans ht.2) (min_le_right _ _)⟩,
        mem_univ _⟩)
  have k : Continuous (fun p : (Config n →L[ℝ] ℝ) × Config n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have m := k.measurable.comp ((measurable_fderiv_with_param ℝ e).prodMk
    ((c.comp continuous_snd).measurable))
  apply m.aestronglyMeasurable.congr
  filter_upwards [cylinder_mem ht] with z hz
  simp only [Function.comp_def,g,min_eq_left hz.2,max_eq_right hz.1]

theorem square_meas (ht : t ∈ Icc 0 T) (l : Label n) :
    AEStronglyMeasurable (fun z => square l (rate γ ε χ l) (F z.1).val z.2) (cylinder n t) := by
  have d := a.derivative_meas ht (firstV l) (firstV_cont l)
  exact ((((rate_cont γ a.heat_pos a.cut.cont a.cut.near l).comp
    continuous_snd).aestronglyMeasurable.mul (d.pow 2)).aemeasurable.div
      (on_cylinder ht a.pde.cont).aemeasurable).aestronglyMeasurable

theorem thermal_meas (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun z => thermal (F z.1).val z.2) (cylinder n t) := by
  unfold thermal
  refine (AEMeasurable.div ?_ (on_cylinder ht a.pde.cont).aemeasurable).aestronglyMeasurable
  apply AEStronglyMeasurable.aemeasurable
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun b _ =>
      (a.derivative_meas ht (fun _ => Pi.single i (basis b)) continuous_const).pow 2

theorem loss_meas (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun z => loss γ ε χ (F z.1).val z.2) (cylinder n t) :=
  (Finset.aestronglyMeasurable_fun_sum _ fun l _ => a.square_meas ht l).add
    (aestronglyMeasurable_const.mul (a.thermal_meas ht))

end Flow
end KacLandau.Barrier.Entropy
end
