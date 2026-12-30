import KacLandau.HierarchyChargeTime

/-! # Removing the two truncations in the distributional tail estimate -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

theorem Distribution.tail (d : Distribution γ T f a v n)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    {U W : ℝ} (i : IntegrableOn (fun t => control γ U W (f t) (a t)) (Ioc 0 T))
    (pos : ∀ t ∈ Ioc 0 T, 0 ≤ control γ U W (f t) (a t))
    (ok : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U W (f t) (a t)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v (n+1) t ≤
      ∫ r in Ioc t T, growthCost (fun r => control γ U W (f r) (a r)) (levelEnergy f v) (n+1) r := by
  let Y := growthCost (fun t => control γ U W (f t) (a t)) (levelEnergy f v) (n+1)
  have y : IntegrableOn Y (Ioc 0 T) := cost_integrable cap i _
  obtain ⟨Z,z,l⟩ := boundary_small h tp info mom sp cap (n+1)
  let E (k : ℕ) := fun t => 2 * mass k (f t) (v (n+1) t)
  let D (k : ℕ) := 2 * √(radius k)
  have j (k) : IntegrableOn (E k) (Ioc 0 T) := mass_time (h.reference mom).toRegular sp m cap _ _
  have av (k) : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      E k t ≤ (∫ r in Ioc t T, Y r) + D k * ∫ r in Ioc t T, |Z r| := by
    refine average_le tp (j k) _ ?_
    intro s b hs sb bt
    obtain ⟨p⟩ := d k s b hs sb bt
    obtain ⟨pw,lt⟩ := p.average sp m hs sb bt (j k)
    have g := z.integrable.abs.const_mul (D k)
    have sub : Ioc s T ⊆ Ioc 0 T := Ioc_subset_Ioc hs.le le_rfl
    rw [← integral_const_mul,← integral_add (y.mono_set sub).integrable
      ((z.mono_set sub).integrable.abs.const_mul (D k))]
    refine lt.trans (ramp_dom hs sb bt pw (y.integrable.fun_add g) ?_)
    filter_upwards [ok,l,ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1)),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1+2))] with t r e ht ut dt
    constructor
    · have a : 0 ≤ levelEnergy f v (n+1) t := integral_nonneg fun _ => sq_nonneg _
      have q : 0 ≤ levelEnergy f v (n+1+2) t := integral_nonneg fun _ => sq_nonneg _
      have b := pos t ht
      unfold Y growthCost D
      positivity
    refine mul_le_mul_of_nonneg_left ?_ (le_min (sub_nonneg.mpr sb.le) (le_max_left _ _))
    obtain ⟨p',l'⟩ := test_lp _ ut k
    have y' := source_lower r ((m _).at_time ht.1) ut p' l' dt
    have x := ((le_abs_self _).trans (e k)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))
    unfold remainder Y growthCost levelEnergy D
    linarith only [x,y']
  filter_upwards [ae_all_iff.mpr av,ae_restrict_of_ae_restrict_of_subset
    Ioc_subset_Icc_self (sp (n+1))] with t ht it
  have q : Tendsto (fun k => (∫ r in Ioc t T, Y r) + D k * ∫ r in Ioc t T, |Z r|)
      atTop (𝓝 (∫ r in Ioc t T, Y r)) := by
    simpa only [D,Real.sqrt_zero,mul_zero,zero_mul,add_zero] using
      (((radius_lim.sqrt.const_mul 2).mul_const (∫ r in Ioc t T, |Z r|)).const_add
        (∫ r in Ioc t T, Y r))
  exact le_of_tendsto_of_tendsto' (mass_limit _ it) q ht

end KacLandau.Hierarchy.Exchange
end
