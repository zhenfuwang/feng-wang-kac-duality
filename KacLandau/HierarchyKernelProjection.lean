import KacLandau.HierarchyKernelBounds

/-! # Strong convergence of both ordered energy terms with moving projections -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T : ℝ} {f : Curve} {a : ScalarField} {n : ℕ} {v : Levels}
variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
include e

/-- Taking (1,0) and (0,1) gives the individual L¹ limits. The
coefficients in the energy identity can also be used directly. -/
theorem Exhaustive.kernel_projection (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A)
    (b c : ℝ) :
    Tendsto (fun j => ∫ t in Ioc 0 T,
      |kernelPart γ f a b c (D.project l j) (v (n+2)) t -
       kernelPart γ f a b c (v n) (v (n+2)) t|) atTop (𝓝 0) ∧
    ∀ t ∈ Icc 0 T,
      Tendsto (fun j => ∫ s in Ioc t T, kernelPart γ f a b c (D.project l j) (v (n+2)) s)
        atTop (𝓝 (∫ s in Ioc t T, kernelPart γ f a b c (v n) (v (n+2)) s)) := by
  obtain ⟨i,k⟩ := interaction_control h info mom ((D.positive 0).trans (D.lt 0))
  let P := D.project l
  let W := fun u => kernelPart γ f a b c u (v (n+2))
  let B := fun t => interactionRate γ f a t * ((|b| + |c|) * A^2)
  have fi : IntegrableOn B (Ioc 0 T) := i.integrable.mul_const _
  have pr (j) := (D.frames l j).projection p.toRegular (e.nonsingular l j)
  have q (j) : Cap (times T) volume (lift f (P j)) A :=
    (D.frames l j).cap_proj p.toRegular (pr j) sp (cap _)
  have bound (j) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), normSq (f t).prob (P j t) ≤ A^2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (q j).bound]
      with t ht
    rw [lift_mass] at ht
    exact ht
  have ep := ae_all_iff.mpr bound
  have sn := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp n)
  have sd := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+2))
  have db := cap_bound cap (n+2)
  have r (j) : AEStronglyMeasurable (W (P j)) (volume.restrict (Ioc 0 T)) :=
    kernel_meas h mom ((D.frames l j).joint_proj p.toRegular (pr j)) (m _) b c
  have r' : AEStronglyMeasurable (W (v n)) (volume.restrict (Ioc 0 T)) :=
    kernel_meas h mom (m _) (m _) b c
  have y (j) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖W (P j) t‖ ≤ B t := by
    filter_upwards [k,sd,bound j,db] with t kt d z ht
    rw [Real.norm_eq_abs]
    exact kernel_dom kt ((D.frames l j).lp_proj t) d z ht.2 b c
  have z : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖W (v n) t‖ ≤ B t := by
    filter_upwards [k,sn,sd,cap_bound cap n,db] with t kt it d bt ht
    rw [Real.norm_eq_abs]
    exact kernel_dom kt it d bt.2 ht.2 b c
  have conv : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => W (P j) t) atTop (𝓝 (W (v n) t)) := by
    filter_upwards [k,sn,sd,ep,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
      (e.strong l sp (cap _))] with t kt it d bt u
    exact kernel_pointwise kt it d (fun j => (D.frames l j).lp_proj t) bt u b c
  constructor
  · conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume.restrict (Ioc 0 T))]
    refine tendsto_integral_of_dominated_convergence (fun t => B t + B t)
      (fun j => ((r j).sub r').norm.congr (ae_of_all _ fun t => Real.norm_eq_abs _))
      (fi.integrable.add fi.integrable) (fun j => ?_) ?_
    · filter_upwards [y j,z] with t u v
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add u v)
    filter_upwards [conv] with t ht
    simpa only [sub_self,abs_zero] using (ht.sub_const (W (v n) t)).abs
  intro t ht
  have sub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc ht.1 le_rfl
  exact tendsto_integral_of_dominated_convergence B
    (fun j => (r j).mono_measure (Measure.restrict_mono sub le_rfl))
    (fi.mono_set sub)
    (fun j => ae_restrict_of_ae_restrict_of_subset sub (y j))
    (ae_restrict_of_ae_restrict_of_subset sub conv)

end KacLandau.Hierarchy.Bridge
end
