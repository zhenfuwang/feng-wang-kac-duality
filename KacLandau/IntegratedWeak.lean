import KacLandau.TimeCap
import KacLandau.Master
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The forward equation in integral form -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  {L : Generator X} {P : PDF X} {F G : ℝ → PDF X} {M T : ℝ}

/-- A weak solution in the integrated sense. The space test has two
continuous derivatives and compact support. Time bounds are essential bounds.
The integral equation specifies the continuous representative. -/
structure IntegratedWeak (L : Generator X) (T : ℝ) (P : PDF X) (F : ℝ → PDF X) : Prop where
  initial : (F 0).prob = P.prob
  bounded : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, F t x ≤ M
  equation : ∀ φ : X → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    IntegrableOn (fun s => ∫ x, L φ x ∂(F s).prob) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (∫ x, φ x ∂(F t).prob) = (∫ x, φ x ∂P.prob) +
      ∫ s in Ioc 0 t, ∫ x, L φ x ∂(F s).prob

theorem IntegratedWeak.cont (h : IntegratedWeak L T P F) {φ : X → ℝ} (d : ContDiff ℝ 2 φ)
    (k : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x ∂(F t).prob) (Icc 0 T) := by
  obtain ⟨i,e⟩ := h.equation φ d k
  exact (continuousOn_const.add (intervalIntegral.continuousOn_primitive i)).congr
    (fun _ ht => e _ ht)

variable [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]

theorem IntegratedWeak.cap (h : IntegratedWeak L T P F) (p : 0 < T) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T, ∀ᵐ x, F t x ≤ M := by
  obtain ⟨A,b⟩ := h.bounded
  exact ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),
    cap_of_weak_cont p b (fun _ d k => h.cont (d.of_le (by norm_cast)) k)⟩

theorem weak_pairing (c : ∀ φ : X → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ x, φ x ∂(F t).prob) (Icc 0 T)) (p : 0 < M)
    (b : ∀ t ∈ Icc 0 T, ∀ᵐ x, F t x ≤ M) {g : X → ℝ} (i : Integrable g) :
    ContinuousOn (fun t => ∫ x, g x ∂(F t).prob) (Icc 0 T) := by
  intro t ht
  have w : WeakTests F (𝓝[Icc 0 T] t) (F t) :=
    fun φ d k => c φ (d.of_le (by norm_cast)) k _ ht
  exact w.extend p (eventually_mem_nhdsWithin.mono b) (b t ht) i

theorem integrated_iff (p : 0 < T) (l : ∀ φ : X → ℝ, ContDiff ℝ 2 φ →
    HasCompactSupport φ → Integrable (L φ)) :
    IntegratedWeak L T P F ↔ BoundedWeak L T P F := by
  constructor
  · intro h
    obtain ⟨M,m,b⟩ := h.cap p
    refine ⟨h.initial,⟨M,b⟩,fun φ d k => ⟨h.cont d k,fun t ht => ?_⟩⟩
    obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := F t) m (b _ (Ioo_subset_Icc_self ht))
    have j := l φ d k
    have c := weak_pairing (fun _ r s => h.cont r s) m b j
    obtain ⟨i,e⟩ := h.equation φ d k
    have u := Icc_mem_nhds ht.1 ht.2
    have z := intervalIntegral.integral_hasDerivAt_right
      (c.intervalIntegrable_of_Icc (μ := volume) p.le |>.mono_set
        (show uIcc 0 t ⊆ uIcc 0 T by
          rw [uIcc_of_le ht.1.le,uIcc_of_le p.le]; exact Icc_subset_Icc_right ht.2.le))
      ⟨_,u,i.aestronglyMeasurable⟩ (c.continuousAt u)
    refine ⟨a.expect_int j,(z.const_add (∫ x, φ x ∂P.prob)).congr_of_eventuallyEq ?_⟩
    filter_upwards [u] with s hs
    rw [e s hs,intervalIntegral.integral_of_le hs.1]
  intro h
  obtain ⟨A,b⟩ := h.bounded
  refine ⟨h.initial,⟨A,(ae_restrict_mem measurableSet_Icc).mono b⟩,fun φ d k => ?_⟩
  have c := weak_pairing (fun g r s => (h.equation g r s).1)
    (show 0 < max 1 A from zero_lt_one.trans_le (le_max_left _ _))
    (fun t ht => (b t ht).mono fun _ hx => hx.trans (le_max_right _ _)) (l φ d k)
  obtain ⟨q,z⟩ := h.equation φ d k
  refine ⟨c.integrableOn_Icc,fun t ht => ?_⟩
  have y := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (q.mono (Icc_subset_Icc_right ht.2)) (fun s hs => (z s ⟨hs.1,hs.2.trans_le ht.2⟩).2)
    ((c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1,h.initial] at y
  rw [y,add_sub_cancel]

end KacLandau
end
