import KacLandau.HierarchyChargeInequality

/-!
# Uniqueness and the projected sign in the localized distributional class

No global weighted gradient bound is required of any level. The solution
is assumed to solve the local linear problems of ChargePatch, including
their pairing identities. The zeroth level may have a nonzero trace.
-/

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

theorem uniqueness
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (d : ∀ n, Distribution γ T f a v n) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  obtain ⟨U,W,i,p,q⟩ := rates h info mom tp
  refine vanish_of_growth i p sp cap ?_
  rintro (_|n) hn
  · exact absurd hn (lt_irrefl _)
  exact (d n).tail h info mom tp sp m cap i p q

theorem differential_zero
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (d : ∀ n, Distribution γ T f a v n) (hn : 0 < n)
    {D : System f T n} {p : Positive f a} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => ∫ s in Ioc t T, (D.frames l j).differential s) atTop (𝓝 0) := by
  have z := uniqueness h info mom tp sp m cap d n hn
  have x : ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t = 0 := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [z] with t ht
    unfold levelEnergy normSq
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with a ha
    simp [ha]
  have k : ∀ᵐ t ∂volume.restrict (Ioc 0 T), interactions γ f a n (v n) v t = 0 := by
    filter_upwards [x,(interaction_control h info mom tp).2,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp n),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+2))] with t xt r it jt
    have b := sameLevel_bound r it
    have c := higherLevel_bound r it jt
    unfold levelEnergy at xt
    simp only [xt,zero_mul,Real.sqrt_zero,mul_zero,abs_nonpos_iff] at b c
    simp [interactions,kernelPart,b,c]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,x,e.differential_limit l h info mom sp m cap]
    with t ht xt et
  have w := integral_eq_zero_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ht.1.le le_rfl) k)
  simpa only [xt,w,neg_zero,zero_div,sub_zero] using et

theorem nonnegative
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (d : ∀ n, Distribution γ T f a v n) (hn : 0 < n)
    {D : System f T n} {p : Positive f a} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n) : D.nonnegativeTails l := by
  filter_upwards [differential_zero h info mom tp sp m cap d hn e l] with t ht ε he
  exact (ht.eventually (le_mem_nhds (neg_lt_zero.mpr he))).frequently

end KacLandau.Hierarchy.Exchange
end
