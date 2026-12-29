import KacLandau.HierarchyTrace

/-!
# The weak–strong test by freezing the spatial profile on subintervals

At time s freeze the spatial test and write D s t for the resulting
scalar rate at time t. If the integrated rate bounds the increment of E
from below, bisecting the time interval gives a lower bound with the
diagonal rate D t t. No derivative, continuity, or even measurability
of E is assumed. We also apply the argument to -E with right endpoints.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Trace

variable {T x y : ℝ} {E : ℝ → ℝ} {D : ℝ → ℝ → ℝ}

def Lower (T : ℝ) (E : ℝ → ℝ) (D : ℝ → ℝ → ℝ) :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
    ∃ s ∈ Icc x y, IntervalIntegrable (D s) volume x y ∧
      (∫ t in x..y, D s t) ≤ E y - E x

/-- Only continuity as the frozen time approaches the observation
time is used. The domination is uniform in the frozen time. -/
def Diagonal (T : ℝ) (D : ℝ → ℝ → ℝ) :=
  ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 T) ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    ContinuousWithinAt (fun s => D s t) (Icc 0 T) t ∧ ∀ s ∈ Icc 0 T, ‖D s t‖ ≤ H t

theorem Diagonal.neg (h : Diagonal T D) : Diagonal T (fun s t => -D s t) := by
  obtain ⟨H,i,b⟩ := h
  refine ⟨H,i,?_⟩
  filter_upwards [b] with t ht
  exact ⟨ht.1.neg,fun s hs => (norm_neg _).trans_le (ht.2 s hs)⟩

theorem Lower.partition (h : Lower T E D) (m : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume x y ∧
      (∫ t in x..y, G t) ≤ E y - E x ∧
      ∀ t ∈ Ioc x y, ∃ s ∈ Icc 0 T,
        dist s t ≤ (y-x)*(1/2:ℝ)^m ∧ G t = D s t := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨s,hs,i,l⟩ := h x y hx hxy hy
    refine ⟨_,i,l,fun t ht => ⟨s,Icc_subset_Icc hx hy hs,?_,rfl⟩⟩
    rw [pow_zero,mul_one,Real.dist_eq,abs_le]
    constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  | succ m ih =>
    let z := (x+y)/2
    have a : x ≤ z := by unfold z; linarith
    have b : z ≤ y := by unfold z; linarith
    obtain ⟨F,i,u,k⟩ := ih hx a (b.trans hy)
    obtain ⟨G,j,v,l⟩ := ih (hx.trans a) b hy
    let U (t) := if t ≤ z then F t else G t
    have r : EqOn F U (uIoc x z) := by
      rw [uIoc_of_le a]
      exact fun _ ht => (ite_eq_left ht.2).symm
    have q : EqOn G U (uIoc z y) := by
      rw [uIoc_of_le b]
      exact fun _ ht => (ite_eq_right ht.1.not_ge).symm
    have ri := IntervalIntegrable.congr r i
    have qj := IntervalIntegrable.congr q j
    refine ⟨U,ri.trans qj,?_,?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals ri qj,
        ← intervalIntegral.integral_congr_ae (.of_forall fun _ ht => r ht),
        ← intervalIntegral.integral_congr_ae (.of_forall fun _ ht => q ht)]
      linarith only [u,v]
    intro t ht
    by_cases w : t ≤ z
    · obtain ⟨s,hs,d,e⟩ := k t ⟨ht.1,w⟩
      exact ⟨s,hs,d.trans_eq (by rw [pow_succ]; unfold z; ring),(ite_eq_left w).trans e⟩
    obtain ⟨s,hs,d,e⟩ := l t ⟨lt_of_not_ge w,ht.2⟩
    exact ⟨s,hs,d.trans_eq (by rw [pow_succ]; unfold z; ring),(ite_eq_right w).trans e⟩

theorem Lower.integrate (h : Lower T E D) (v : Diagonal T D)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    IntegrableOn (fun t => D t t) (Ioc x y) ∧
      (∫ t in Ioc x y, D t t) ≤ E y - E x := by
  obtain ⟨H,i,b⟩ := v
  have sub := Ioc_subset_Ioc hx hy
  have bd := ae_restrict_of_ae_restrict_of_subset sub b
  choose G j u k using fun m => h.partition m hx hxy hy
  have meas (m) : AEStronglyMeasurable (G m) (volume.restrict (Ioc x y)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (j m)).1
  have lim : ∀ᵐ t ∂volume.restrict (Ioc x y), Tendsto (fun m => G m t) atTop (𝓝 (D t t)) := by
    filter_upwards [bd,ae_restrict_mem measurableSet_Ioc] with t ht it
    choose s a d e using fun m => k m t it
    have r : Tendsto s atTop (𝓝[Icc 0 T] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,.of_forall a⟩
      have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (y-x)
      rw [mul_zero] at z
      exact squeeze_zero (fun _ => dist_nonneg) d z
    exact (ht.1.tendsto.comp r).congr fun m => (e m).symm
  constructor
  · refine (i.mono_set sub).mono' (aestronglyMeasurable_of_tendsto_ae _ meas lim) ?_
    filter_upwards [bd,ae_restrict_mem measurableSet_Ioc] with t ht it
    exact ht.2 t (Ioc_subset_Icc_self (sub it))
  have w (m) : ∀ᵐ t ∂volume.restrict (Ioc x y), ‖G m t‖ ≤ H t := by
    filter_upwards [bd,ae_restrict_mem measurableSet_Ioc] with t ht it
    obtain ⟨s,hs,_,e⟩ := k m t it
    rw [e]
    exact ht.2 s hs
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence H meas (i.mono_set sub) w lim)
    (.of_forall fun m => ?_)
  rw [← intervalIntegral.integral_of_le hxy]
  exact u m

theorem diagonal_balance (v : Diagonal T D) (l : Lower T E D)
    (r : Lower T (fun t => -E t) (fun s t => -D s t)) (hy : y ∈ Icc 0 T) :
    IntegrableOn (fun t => D t t) (Ioc 0 y) ∧
      E y = E 0 + ∫ t in Ioc 0 y, D t t := by
  obtain ⟨i,h⟩ := l.integrate v le_rfl hy.1 hy.2
  have q := (r.integrate v.neg le_rfl hy.1 hy.2).2
  rw [integral_neg] at q
  exact ⟨i,by linarith only [h,q]⟩

end KacLandau.Hierarchy.Trace
end
