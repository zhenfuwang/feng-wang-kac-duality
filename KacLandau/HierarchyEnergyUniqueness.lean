import KacLandau.HierarchyEnergyStrip

/-! # Infinite hierarchy uniqueness in the weak variational class -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

def StripEquations (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (n : ℕ) :=
  ∀ δ, 0 < δ → δ < T → ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
    Nonempty (WeakStrip γ δ T f a v n V)

theorem strip_tail (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (c : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (eq : StripEquations γ T f a v n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ≤
      ∫ r in Ioc t T, budget γ f a v n r := by
  have k : ∀ᵐ t ∂volume, ∀ j, radius j < T → t ∈ Ioc (radius j) T →
      levelEnergy f v n t ≤ ∫ r in Ioc t T, budget γ f a v n r := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun jt => ?_
    obtain ⟨V,m,d,⟨q⟩⟩ := eq _ (radius_pos j) jt
    exact (ae_restrict_iff' measurableSet_Ioc).mp
      (q.tail h info mom (radius_pos _).le jt sp c)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae k] with t ht u
  obtain ⟨j,hj,y⟩ := ((radius_lim.eventually (gt_mem_nhds ht.1)).and
    (radius_lim.eventually (gt_mem_nhds tp))).exists
  exact u j y ⟨hj,ht.2⟩

/-- Applies also when the zeroth level has nonzero terminal data. -/
theorem strip_vanish (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (c : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (eq : ∀ n, 0 < n → StripEquations γ T f a v n) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 :=
  vanish_of_tail h info mom tp sp c fun n hn => strip_tail h info mom tp sp c (eq n hn)

/-- With homogeneous terminal conditions at every level the entire hierarchy vanishes. -/
theorem strip_uniqueness (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (c : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (eq : ∀ n, StripEquations γ T f a v n) :
    ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  have j := (interaction_control h info mom tp).1
  have z := measurable_energy_uniqueness (E := levelEnergy f v) (sq_nonneg A) (cap_bound c)
    (fun _ _ => Real.sqrt_nonneg _) j (budget_integrable c j)
    (fun n => strip_tail h info mom tp sp c (eq n))
  intro n
  have w := z n
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at w
  filter_upwards [w,sp n] with t ht it
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) it.integrable_sq).mp ht).mono
    fun _ hx => sq_eq_zero_iff.mp hx

end KacLandau.Hierarchy.Bridge
end
