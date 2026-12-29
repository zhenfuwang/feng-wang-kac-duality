import KacLandau.HierarchyIntegrals

/-! # Time integrability and endpoint ramps for the fourteen pairings

Use the same projected tests at each finite particle number and at
the limit. Integrability of each scalar contraction precedes evaluation
of its time integral, including tests that reach the terminal time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Compactness Scaling

variable {R : ℕ} {f : Curve} {a : ScalarField} {γ M T s A : ℝ} {p q : Fin R} {S : Labels R}
    {v : Levels} {U : ℝ → Config R → ℝ} {Φ : Family} {σ : ℕ → ℕ}

def onSlice (f : Curve) (J : Weights R) (v : Levels) (t : ℝ) : Data R :=
  fun k u => ∫ x, v u.card t (x ∘ slot u) * J k t x ∂law R (f t).prob

def contractions (f : Curve) (J : Weights R) (p q : Fin R) (S : Labels R) (v : Levels)
    (t : ℝ) : Term → ℝ := termsOf p q S (onSlice f J v t)

theorem projected_slices (h : Regular f a) {J : Weights R} (r : ∀ k, PairTest f T (J k)) :
    ∃ G : Fields R, Admissible f T G ∧ ∀ v, Slices T v →
      Bridge.slice f G v =ᵐ[times T] onSlice f J v := by
  choose G y z using fun k u => (r k).reduces u
  refine ⟨G,fun k u => (y k u).mixed h,fun v m => ?_⟩
  unfold times
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ k u, Bridge.slice f G v t k u = onSlice f J v t k u := by
    have : Countable (Kind R) := by
      let e : (Fin R × Fin R) ⊕ Bool → Kind R
        | .inl x => .edge x.1 x.2
        | .inr true => .score
        | .inr false => .kernel
      have l : Function.Surjective e := by
        rintro (⟨i,j⟩|_|_)
        · exact ⟨.inl (i,j),rfl⟩
        · exact ⟨.inr false,rfl⟩
        · exact ⟨.inr true,rfl⟩
      exact l.countable
    exact ae_all_iff.mpr fun k => ae_all_iff.mpr fun u =>
      ((z k u).and (m u.card)).mono fun t ht => ht.1 _ ht.2
  exact e.mono fun t ht => funext fun k => funext (ht k)

theorem time_integrable (h : Regular f a) {J : Weights R} (r : ∀ k, PairTest f T (J k))
    (z : 0 ≤ T) (b : Bridge.bounded f T v) (sv : Slices T v) (p q : Fin R)
    (S : Labels R) (i : Term) :
    (∀ k u, ∀ᵐ t ∂times T, Integrable (fun x => v (Finset.card u) t (x ∘ slot u) * J k t x)
      (law R (f t).prob)) ∧
    IntegrableOn (fun t => contractions f J p q S v t i) (Icc 0 T) := by
  obtain ⟨G,g,e⟩ := projected_slices h r
  have x := e v sv
  constructor
  · intro k u
    unfold times
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ((r k).int.and (sv u.card)).mono fun _ ht => ht.2.pair ht.1
  have entry (k u) : IntegrableOn (fun t => onSlice f J v t k u) (Icc 0 T) :=
    (Bridge.entry_int b g k u).congr (x.mono fun t ht => congrFun (congrFun ht k) u)
  let D : Data R := fun k u => ∫ t in (0:ℝ)..T, (t-0) * onSlice f J v t k u
  have c := Bridge.rows (s := 0) (T := T) p q S (M := onSlice f J v) (D := D)
    (fun k u => ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le z).mpr
      ((entry k u).mono_set Ioc_subset_Icc_self),rfl⟩) i
  rw [IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le z).mp c.time

theorem ramp_eq {J : Weights R} {G : Fields R} (hs : s ∈ Ioo 0 T)
    (e : Bridge.slice f G v =ᵐ[times T] onSlice f J v) :
    Trace.ramp s T (Bridge.row f G p q S v) = Trace.ramp s T (contractions f J p q S v) := by
  funext i
  simp only [Trace.ramp,intervalIntegral.integral_of_le hs.2.le]
  have sub : Ioc s T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)
  have y : Bridge.slice f G v =ᵐ[volume.restrict (Ioc s T)] onSlice f J v :=
    ae_mono (Measure.restrict_mono_set _ sub) e
  exact integral_congr_ae (y.mono fun t ht => by simp only [Bridge.row,contractions,ht])

theorem endpoint_ramps (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (hp : p ∉ S) (hq : q ∉ S) (d : p ≠ q) (u : SmoothTest U)
    (w : TestsLimit f T Φ σ v) (b : Bridge.bounded f T v) (sv : Slices T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f Φ m N)) A)
    (m : ∀ N, Slices T (unscaled f Φ N)) :
    let J := adjoint γ f a p q U
    let Y := contractions f J p q S
    (∀ i, IntegrableOn (fun t => Y v t i) (Icc 0 T)) ∧
    (∀ N i, IntegrableOn (fun t => Y (unscaled f Φ N) t i) (Icc 0 T)) ∧
    ∀ s ∈ Ioo 0 T, ∀ i, Tendsto (fun n => rescale S.card (σ n)
      (Trace.ramp s T (Y (unscaled f Φ (σ n)))) i) atTop (𝓝 (Trace.ramp s T (Y v) i)) := by
  intro J Y
  have r : ∀ k, PairTest f T (J k) := adjoint_test h info moment z d u
  have reg := (h.reference moment).toRegular
  have c (N) := Bridge.bounded_unscaled (Φ := Φ) (fun n => cap n N)
  refine ⟨fun i => (time_integrable reg r z.le b sv p q S i).2,
    fun N i => (time_integrable reg r z.le (c N) (m N) p q S i).2,fun s hs i => ?_⟩
  obtain ⟨G,g,e⟩ := projected_slices reg r
  have l := term_limit hp hq d w (Bridge.ramp_admissible hs g) i
  have j (v : Levels) (b : Bridge.bounded f T v) (sv : Slices T v) :
      termsOf p q S (table f T (Bridge.rampFields s T G) v) i = Trace.ramp s T (Y v) i := by
    rw [← ramp_eq (p := p) (q := q) (S := S) hs (e v sv)]
    exact (Bridge.integrated hs b g p q S i).eval.symm
  rw [j v b sv] at l
  exact l.congr fun n => congrArg (Scaling.weight (σ n) (level S.card i) * ·)
    (j _ (c (σ n)) (m (σ n)))

end KacLandau.Hierarchy.Rows
end
