import KacLandau.HierarchyDirectRamp

/-! # Identification of the distributional equation on arbitrary compact tests -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense
variable {η ξ : ℝ → ℝ} {g U G W : ℝ → Config (n+1) → ℝ}
    {ψ : Config (n+1) → ℝ}

def value (γ : ℝ) (f : Curve) (a : ScalarField) (v : Levels)
    (η ξ : ℝ → ℝ) (ψ : Config (n+1) → ℝ) (t : ℝ) :=
  η t * functional γ f a v n t (fun x => ψ x / (f t).tensor (n+1) x) +
    action basisAt (fun i j => block γ f i j t) 0
      (fun x => (∑ l, cBar γ (f t).val (x l)) * (η t * v (n+1) t x) + ξ t * v (n+1) t x)
      (fun x => η t * v (n+1) t x) ψ

theorem local_iff (p : Positive f a) (s : ∀ t, 0 < t → Spatial γ (f t).val)
    (d : Represents γ T f a v g) (i : MemLp (lift f g) 2 (space (n+1) T))
    (j : ∀ᵐ t ∂times T, MemLp (fun x => lift f (v (n+1)) (t,x)) 2 volume)
    (hr : r ∈ Ioo 0 T)
    (u : ∀ᵐ t ∂volume.restrict (Ioc r T), ∀ x, U t x = η t * v (n+1) t x)
    (y : ∀ᵐ t ∂volume.restrict (Ioc r T), ∀ x, G t x = η t * g t x)
    (w : ∀ᵐ t ∂volume.restrict (Ioc r T), ∀ x, W t x = ξ t * v (n+1) t x)
    (e : Continuous ψ) (k : HasCompactSupport ψ) :
    ((∫ t in r..T, ∫ x, η t * v (n+1) t x * ψ x) =
      (T-r)*0 - ∫ t in r..T, (t-r) * value γ f a v η ξ ψ t) ↔
    ((∫ t in r..T, ∫ x, U t x * ψ x) = (T-r)*0 - ∫ t in r..T, (t-r) *
      action basisAt (fun i j => block γ f i j (max r (min t T))) 0
        (localRhs γ (2*r) T f U G W t) (U t) ψ) := by
  have sub : Ioc r T ⊆ Icc 0 T := (Ioc_subset_Ioc hr.1.le le_rfl).trans Ioc_subset_Icc_self
  simp only [intervalIntegral.integral_of_le hr.2.le]
  have l : (fun t => ∫ x, η t * v (n+1) t x * ψ x) =ᵐ[volume.restrict (Ioc r T)]
      (fun t => ∫ x, U t x * ψ x) := by
    filter_upwards [u] with t ut
    simp only [ut]
  rw [integral_congr_ae l]
  have z : (fun t => (t-r) * value γ f a v η ξ ψ t) =ᵐ[volume.restrict (Ioc r T)]
      (fun t => (t-r) * action basisAt (fun i j => block γ f i j (max r (min t T))) 0
        (localRhs γ (2*r) T f U G W t) (U t) ψ) := by
    filter_upwards [u,y,w,ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset sub (raw_source p d e k),
      ae_restrict_of_ae_restrict_of_subset sub j,
      ae_restrict_of_ae_restrict_of_subset sub (slices_l2 i)] with t a' b' c' ht q it jt
    have tp := hr.1.trans ht.1
    simp only [value,localRhs,a',b',c',q,action,← add_sub_assoc,show 2*r/2 = r by ring,
      min_eq_left ht.2,max_eq_right ht.1.le]
    rw [join_integrals p tp (s t tp) (g := g t) (u := v (n+1) t) jt it e k (η t) (ξ t)]
  rw [integral_congr_ae z]

end Dense

set_option maxHeartbeats 700000 in
theorem ProductEquation.distributional (q : ProductEquation γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) :
    Distributional γ T f a v := by
  intro n η ξ ac diff off bd ψ e k r hr
  obtain ⟨g,j,d⟩ := represent h info mom tp sp m cap n
  have i := forcing_lp d j h info mom tp sp m cap
  have p := positive_reference h mom
  have l : ContinuousOn η (Icc 0 T) := by simpa only [uIcc_of_le tp.le] using ac.continuousOn
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn l
  have y : AEStronglyMeasurable η (times T) := l.aestronglyMeasurable measurableSet_Icc
  have c : ∀ᵐ t ∂times T, ‖η t‖ ≤ C := (ae_restrict_mem measurableSet_Icc).mono b
  have z : AEStronglyMeasurable ξ (times T) :=
    (measurable_deriv η).aestronglyMeasurable.congr (diff.mono fun _ ht => ht.deriv)
  obtain ⟨U,u,u'⟩ := Dense.multiplier p hr (m _) (cap (n+1)).l2 y c
  obtain ⟨G,g₁,g'⟩ := Dense.multiplier p hr j i y c
  obtain ⟨W,w,w'⟩ := Dense.multiplier p hr (m _) (cap (n+1)).l2 z (ae_of_all _ bd.choose_spec)
  have E := fun (φ : Config (n+1) → ℝ) =>
    Dense.local_iff p (fun _ => h.spatial) d i (cap (n+1)).slices hr u' g' w' (ψ := φ)
  refine (E ψ e.continuous k).mpr ?_
  have src : LocalField T (localRhs γ (2*r) T f U G W) := by
    unfold localRhs
    rw [show 2*r/2 = r by ring]
    exact loc_sum (loc_sum g₁ (scalar_local h mom hr.1 hr.2 u)) w
  refine Dense.extend_ramp u src (matrix_local h mom hr.1 hr.2 u) hr e k ?_
  intro l y
  exact (E (fun x => Dense.K l (x-y))
    ((Dense.smooth l).continuous.comp (continuous_id.sub continuous_const))
    ((Dense.compact l).comp_homeomorph (Homeomorph.subRight y))).mp
    (q n η ξ ac diff off bd (fun i => Dense.shift (y i) l)
      (fun i => Dense.shift_profile (y i) l) (fun i => Dense.shift_compact (y i) l) r hr)

end KacLandau.Hierarchy.Exchange.Physical
end
