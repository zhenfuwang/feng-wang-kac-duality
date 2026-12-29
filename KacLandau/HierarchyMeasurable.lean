import KacLandau.HierarchyProfile
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Jointly measurable versions of the collision-walk dual

At fixed radius the ball average is continuous in time by duality and
measurable in the center by Fubini. Lebesgue differentiation supplies
a common measurable choice with the correct section at every time.
-/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace KacLandau.Hierarchy.Version

variable {N : ℕ} {γ T : ℝ} {W : ℝ → Test (Config N)} {w : Test (Config N)}

def mean (W : ℝ → Test (Config N)) (T r t : ℝ) (x : Config N) :=
  ⨍ y in closedBall x r, W (min t T) y

theorem mean_meas (h : Represents γ T w W) (a : -3 ≤ γ) (b : γ ≤ 1) (r : ℝ) :
    Measurable (Function.uncurry (mean W T r)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    let S := closedBall x r
    have m : MeasurableSet S := isClosed_closedBall.measurableSet
    have j : Integrable (S.indicator fun _ => (1:ℝ)) :=
      (integrable_indicator_iff m).mpr (integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne)
    have c := (h.continuous a b j).comp_continuous (continuous_id.min (continuous_const (y := T)))
      (fun t => mem_Iic.mpr (min_le_right (id t) T))
    have e (t) : mean W T r t x =
        (volume.real S)⁻¹ • pair (S.indicator fun _ => 1) (W (min t T)) := by
      rw [mean,setAverage_eq,pair]
      rw [← integral_indicator m]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases e : y ∈ S <;> simp [e]
    simp_rw [e]
    exact (continuous_const (y := (volume.real S)⁻¹)).smul c
  intro t
  let H (z : Config N × Config N) :=
    if dist z.2 z.1 ≤ r then W (min t T) z.2 else 0
  have m : Measurable H := Measurable.ite
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    ((W _).meas.comp measurable_snd) measurable_const
  have e (x : Config N) : mean W T r t x =
      (volume.real (closedBall (0 : Config N) r))⁻¹ • ∫ y, H (x,y) := by
    rw [mean,setAverage_eq,← integral_indicator isClosed_closedBall.measurableSet]
    simp only [Measure.real,Measure.addHaar_closedBall_center volume x,indicator,mem_closedBall,H]
  rw [funext e]
  exact (measurable_const (a := (volume.real (closedBall (0 : Config N) r))⁻¹)).smul
    (m.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

def representative (W : ℝ → Test (Config N)) (T t : ℝ) (x : Config N) :=
  limUnder atTop fun j => mean W T (radius j) t x

theorem rep_meas (h : Represents γ T w W) (a : -3 ≤ γ) (b : γ ≤ 1) :
    Measurable (Function.uncurry (representative W T)) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun j => Function.uncurry (mean W T (radius j)))
    (fun j => (mean_meas h a b (radius j)).stronglyMeasurable)).measurable

theorem rep_ae (W : ℝ → Test (Config N)) {t : ℝ} (e : t ≤ T) :
    representative W T t =ᵐ[volume] (W t).val := by
  have b : LocallyIntegrable (W t).val volume := by
    refine locallyIntegrable_iff.mpr fun s hs => ?_
    exact IntegrableOn.of_bound hs.measure_lt_top (W t).meas.aestronglyMeasurable 1
      (ae_of_all _ (W t).norm_le)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume b 1] with x hx
  have v : Tendsto radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_lim,.of_forall radius_pos⟩
  have k := hx (fun _ => x) radius v (.of_forall fun j => by
    simpa only [mem_closedBall,dist_self,one_mul] using (radius_pos j).le)
  unfold representative mean
  rw [min_eq_left e]
  exact k.limUnder_eq

theorem symmetric_version (h : Represents γ T w W) (a : -3 ≤ γ) (b : γ ≤ 1)
    (sy : ∀ t (ρ : Perm N) x, W t (x ∘ ρ) = W t x) :
    ∃ U : ℝ → Test (Config N), Represents γ T w U ∧
      (∀ t (ρ : Perm N) x, U t (x ∘ ρ) = U t x) ∧
      (∀ t, (U t).val =ᵐ[volume] (W t).val) ∧
      Measurable (fun z : ℝ × Config N => U (min z.1 T) z.2) := by
  let D : ℝ × Config N → ℝ := fun z => min 1 (max 0 (representative W T z.1 z.2))
  have dm : Measurable D := measurable_const.min (measurable_const.max (rep_meas h a b))
  let V (t) : Test (Config N) := ⟨fun x => D (t,x),dm.comp measurable_prodMk_left,
    fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩⟩
  let U (t) := if t ≤ T then BackwardLimit.average (V t) else W t
  have eq (t) : (U t).val =ᵐ[volume] (W t).val := by
    by_cases p : t ≤ T
    · have r (ρ : Perm N) : MeasurePreserving (fun x : Config N => x ∘ ρ) volume volume := by
        rw [volume_pi]
        exact (measurePreserving_piCongrLeft (fun _ : Fin N => (volume : Measure Velocity)) ρ).symm
      have l : ∀ᵐ x : Config N, ∀ ρ : Perm N, V t (x ∘ ρ) = W t x := by
        rw [ae_all_iff]
        intro ρ
        filter_upwards [(r ρ).quasiMeasurePreserving.ae (rep_ae W p)] with x hx
        change min 1 (max 0 (representative W T t (x ∘ ρ))) = _
        rw [hx,sy,max_eq_right ((W t).nonneg _),min_eq_right ((W t).le_one _)]
      filter_upwards [l] with x hx
      have k : (Fintype.card (Perm N) : ℝ) ≠ 0 := by positivity
      simp only [U,ite_eq_left p,BackwardLimit.average,hx,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,inv_mul_cancel_left₀ k]
    simp [U,p]
  refine ⟨U,?_,?_,eq,?_⟩
  · intro t g j
    rw [h t g j]
    exact integral_congr_ae ((eq t).mono fun x hx => congrArg (g x * ·) hx.symm)
  · intro t ρ x
    by_cases e : t ≤ T
    · simpa only [U,ite_eq_left e] using BackwardLimit.average_symm (V t) ρ x
    simpa only [U,ite_eq_right e] using sy t ρ x
  simp only [U,ite_eq_left (min_le_right _ _),BackwardLimit.average]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun ρ _ =>
    dm.comp ((measurable_fst.min measurable_const).prodMk ((reindex_meas ρ).comp measurable_snd)))

end KacLandau.Hierarchy.Version
end
