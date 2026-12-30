import KacLandau.HierarchyDirectUpper

/-! # A common integrable upper bound for the corrected remainder -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

def adjusted (γ M L : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (n : ℕ) (s B : ℝ) (k : ℕ) (t : ℝ) :=
  ramp s B t * (remainder γ k n f a v t +
    correction γ M L (f t) (a t) (v (n+1) t) k) - window s B t * mass k (f t) (v (n+1) t)

theorem small_radius (k : ℕ) : radius k ≤ 1 ∧ √(radius k) ≤ 1 := by
  have p : radius k ≤ 1 := by
    rw [radius,div_le_one (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  exact ⟨p,Real.sqrt_le_one.mpr p⟩

theorem correction_le (s : Good γ M L P b) (m : Measurable φ)
    (i : MemLp φ 2 (law (n+1) P.prob)) (c : normSq P.prob φ ≤ A^2)
    (u : 0 ≤ control γ M L P b) (k : ℕ) :
    correction γ M L P b φ k ≤ 2 * |expense (n+1) M L| +
      ((n+1 : ℕ) : ℝ) * (control γ M L P b * A^2) := by
  have r := radius_pos k
  obtain ⟨j,z⟩ := Exchange.test_lp P i k
  rw [correction,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  refine add_le_add (mul_le_mul ?_ (le_abs_self _) ?_ ?_) ?_
  · linarith only [(small_radius k).1,(small_radius k).2]
  · exact sum_nonneg fun i _ => mul_nonneg (price_nn s.density i)
      (zero_le_one.trans s.density.large)
  · norm_num
  exact (le_abs_self _).trans ((exchange_bound s (test_m k m) j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (z.trans c) u) (by positivity)))

theorem majorant (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (sp : Rows.Spatial f T v)
    (m : ∀ j, Rows.Joint (v j)) (cap : ∀ j, Cap (times T) volume (lift f (v j)) A)
    {U : ℝ} (r : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Good γ U L (f t) (a t))
    (w : IntegrableOn (fun t => control γ U L (f t) (a t)) (Ioc 0 T))
    (u : ∀ t ∈ Ioc 0 T, 0 ≤ control γ U L (f t) (a t))
    (n : ℕ) (sb : s < B) :
    ∃ Z, IntegrableOn Z (Ioc 0 T) ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ k, adjusted γ U L f a v n s B k t ≤ Z t := by
  obtain ⟨W,d,e⟩ := boundary_small h tp info mom sp cap (n+1)
  let C := 2 * |expense (n+1) U L|
  have l : IntegrableOn (fun _ => C) (Ioc (0:ℝ) T) := integrableOn_const measure_Ioc_lt_top.ne
  have j := ((cost_integrable cap w (n+1)).integrable.div_const 2)
  have g := (w.integrable.mul_const (A^2)).const_mul ((n+1 : ℕ) : ℝ)
  refine ⟨_,((d.integrable.abs.fun_add j.abs).fun_add (l.integrable.fun_add g)).const_mul (B-s),?_⟩
  filter_upwards [r,e,ae_restrict_mem measurableSet_Ioc,cap_bound cap (n+1),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1)),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+1+2))]
    with t rt et ht ct it jt k
  have mt := (m (n+1)).at_time ht.1
  have ct' := u t ht
  have a := correction_le rt mt it ct.2 ct' k
  obtain ⟨o,y⟩ := Exchange.test_lp (f t) it k
  have b := source_lower rt mt it o y jt
  have p : 0 ≤ window s B t := indicator_nonneg (fun _ _ => zero_le_one) _
  have q : 0 ≤ mass k (f t) (v (n+1) t) :=
    integral_nonneg fun _ => mul_nonneg (shellCut_nn _ _) (energy_nn _ _)
  rw [adjusted,remainder,sub_eq_add_neg (boundary _ _ _ _)]
  refine (sub_le_self _ (mul_nonneg p q)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (show ramp s B t ≤ B-s from min_le_left _ _) (by unfold C; positivity)))
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) a)
    (le_min (sub_nonneg.mpr sb.le) (le_max_left _ _))
  · exact (le_abs_self _).trans ((et k).trans ((mul_le_mul_of_nonneg_left
      (le_abs_self _) (Real.sqrt_nonneg _)).trans (mul_le_of_le_one_left (abs_nonneg _)
        (small_radius k).2)))
  · refine le_trans ?_ (le_abs_self _)
    unfold growthCost levelEnergy
    linarith only [b]

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
