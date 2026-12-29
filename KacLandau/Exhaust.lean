import KacLandau.WeakLimit

/-!
# No loss of mass on noncompact velocity space

Weak L² convergence need not preserve a probability integral. In the application
the sublevel sets of total kinetic energy are invariant. Their finite volumes
allow us to test with their indicators before passing to all bounded tests.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace KacLandau

structure Exhaust (X : Type*) [MeasureSpace X] where
  sets : ℕ → Set X
  meas : ∀ n, MeasurableSet (sets n)
  mono : Monotone sets
  finite : ∀ n, volume (sets n) < ⊤
  cover : ⋃ n, sets n = univ

variable {X : Type*} [MeasureSpace X]

namespace Exhaust

variable (D : Exhaust X)

theorem tendsto {f : X → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x in D.sets n, f x) atTop (𝓝 (∫ x, f x)) := by
  simpa only [D.cover,setIntegral_univ] using
    tendsto_setIntegral_of_monotone D.meas D.mono hf.integrableOn

theorem recover {f g : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ n, IntegrableOn f (D.sets n)) (hg : Integrable g)
    (hp : ∀ x, 0 ≤ g x) (he : ∀ n, (∫ x in D.sets n, f x) = ∫ x in D.sets n, g x) :
    Integrable f ∧ (∫ x, f x) = ∫ x, g x := by
  let ν := fun a : X → ℝ => volume.withDensity (fun x => ENNReal.ofReal (a x))
  have a : ν f univ = ν g univ := by
    rw [← D.cover,D.mono.measure_iUnion,D.mono.measure_iUnion]
    apply iSup_congr
    intro i
    rw [show ν f (D.sets i) = _ from withDensity_apply _ (D.meas i),
      show ν g (D.sets i) = _ from withDensity_apply _ (D.meas i),
      ← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ hn),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (ae_of_all _ hp),he]
  have v : Integrable f := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)]
    have e (b : X → ℝ) : ν b univ = ∫⁻ x, ENNReal.ofReal (b x) := by
      rw [show ν b univ = _ from withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← e,a,e]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mp hg.2
  exact ⟨v,tendsto_nhds_unique (D.tendsto v) ((D.tendsto hg).congr fun n => (he n).symm)⟩

theorem mem {f : X → ℝ} (m : Measurable f) (i : ℕ) {C : ℝ}
    (h : ∀ x ∈ D.sets i, |f x| ≤ C) : MemLp ((D.sets i).indicator f) 2 := by
  refine (memLp_indicator_const (μ := volume) 2 (D.meas i) C
    (.inr (D.finite i).ne)).mono (m.indicator (D.meas i)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ D.sets i
  · simpa only [indicator_of_mem hx,Real.norm_eq_abs] using (h x hx).trans (le_abs_self C)
  · simp [hx]

theorem local_lim {p : ℕ → PDF X} {F : X → ℝ}
    (l : ∀ g : X → ℝ, MemLp g 2 →
      Tendsto (fun m => ∫ x, p m x * g x) subnet (𝓝 (∫ x, F x * g x)))
    {g : X → ℝ} (hg : Measurable g) (i : ℕ) {C : ℝ} (b : ∀ x ∈ D.sets i, |g x| ≤ C) :
    Tendsto (fun m => ∫ x in D.sets i, p m x * g x) subnet (𝓝 (∫ x in D.sets i, F x * g x)) := by
  have h := l _ (D.mem hg i b)
  simp_rw [← indicator_mul_right,integral_indicator (D.meas i)] at h
  exact h

include D in
theorem test_lim {p : ℕ → PDF X} {F : PDF X}
    (l : ∀ g : X → ℝ, MemLp g 2 →
      Tendsto (fun m => ∫ x, p m x * g x) subnet (𝓝 (∫ x, F x * g x)))
    (w : Test X) : Tendsto (fun m => pair (p m).val w) subnet (𝓝 (pair F.val w)) := by
  have low (v : Test X) (a : ℝ) (ha : a < pair F.val v) :
      ∀ᶠ m in subnet, a < pair (p m).val v := by
    obtain ⟨i,hi⟩ := ((D.tendsto (v.mul F.int)).eventually (lt_mem_nhds ha)).exists
    have z := D.local_lim l v.meas i (fun x _ => (Real.norm_eq_abs _).symm.le.trans (v.norm_le x))
    filter_upwards [z.eventually (lt_mem_nhds hi)] with m hm
    exact hm.trans_le (setIntegral_le_integral (v.mul (p m).int) (ae_of_all _ fun x =>
      mul_nonneg ((p m).nonneg x) (v.nonneg x)))
  refine tendsto_order.mpr ⟨low w,fun a ha => ?_⟩
  let v : Test X := ⟨fun x => 1 - w x,measurable_const.sub w.meas,
    fun x => ⟨sub_nonneg.mpr (w.le_one x),sub_le_self _ (w.nonneg x)⟩⟩
  have e (q : PDF X) : pair q.val v = 1 - pair q.val w := by
    change (∫ x, q x * (1 - w x)) = _
    simp only [mul_sub,mul_one,integral_sub q.int (w.mul q.int),q.mass,pair]
  filter_upwards [low v (1-a) (by rw [e]; linarith)] with m hm
  rw [e] at hm
  linarith

theorem weak_pdf (p : ℕ → PDF X) (q : PDF X) {C : ℝ} (hc : 0 ≤ C)
    (cap : ∀ m, ∀ᵐ x, p m x ≤ C)
    (same : ∀ m i, (∫ x in D.sets i, p m x) = ∫ x in D.sets i, q x) :
    ∃ F : PDF X, (∀ x, F x ≤ C) ∧
      (∀ g : X → ℝ, MemLp g 2 →
        Tendsto (fun m => ∫ x, p m x * g x) subnet (𝓝 (∫ x, F x * g x))) ∧
      ∀ w : Test X, Tendsto (fun m => pair (p m).val w) subnet (𝓝 (pair F.val w)) := by
  obtain ⟨f,m,_,b,l⟩ := PDF.weak_bounded p hc cap
  have i (k) : IntegrableOn f (D.sets k) :=
    IntegrableOn.of_bound (D.finite k) m.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (b x).1]; exact (b x).2)
  have e (k) : (∫ x in D.sets k, f x) = ∫ x in D.sets k, q x := by
    have z := D.local_lim l (measurable_const (a := (1:ℝ))) k (C := 1) (by simp)
    simp only [mul_one,same] at z
    exact tendsto_nhds_unique z tendsto_const_nhds
  obtain ⟨h,r⟩ := D.recover m (fun x => (b x).1) i q.int q.nonneg e
  let F : PDF X := ⟨f,m,fun x => (b x).1,h,r.trans q.mass⟩
  exact ⟨F,fun x => (b x).2,l,D.test_lim (F := F) l⟩

end Exhaust
end KacLandau
end
