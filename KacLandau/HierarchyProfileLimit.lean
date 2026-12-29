import KacLandau.HierarchyJoint
import KacLandau.WeakStar

/-! # From spatial convergence to regular representatives and traces

The time-space tests include the difference between two candidate
limits. This identifies a representative at the endpoint, where
space-time convergence in isolation would impose no constraint. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace KacLandau.Hierarchy
open Compactness Rows
variable {n : ℕ} {T c B : ℝ} {f : Curve} {a : ScalarField} {Φ : Family} {v : Levels}
    {σ : ℕ → ℕ}

abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Icc 0 T)

theorem trace_cap (h : Regular f a) (T c : ℝ) (n : ℕ) :
    Cap (times T) volume (lift f (traceProfile c n)) c := by
  refine ⟨?_,ae_of_all _ fun t => lift_slice f _ _ measurable_const (memLp_const _),
    ae_of_all _ fun t => ?_⟩
  · unfold times
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lift_meas h measurable_const
  rw [lift_mass]
  by_cases hn : n = 0
  · simp [traceProfile,hn]
  simp [traceProfile,hn,sq_nonneg]

theorem mixed_l2 {g : ℝ × Config n → ℝ} (j : MemLp g 2 ((times T).prod volume)) :
    MixedTest (times T) volume g := by
  refine ⟨j.aestronglyMeasurable,slices_l2 j,?_⟩
  have k : Integrable (mass volume g) (times T) := j.integrable_sq.integral_prod_left
  exact ((integrable_const (1:ℝ)).fun_add k).mono_nonneg
    k.aemeasurable.sqrt.aestronglyMeasurable (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (ae_of_all _ fun t => Real.sqrt_le_iff.mpr ⟨add_nonneg one_pos.le
      (integral_nonneg fun _ => sq_nonneg _),by nlinarith [sq_nonneg (mass volume g t + 1/2)]⟩)

theorem sub_lift (f : Curve) (u v : ℝ → Config n → ℝ) :
    lift f (u - v) = lift f u - lift f v := by
  funext z
  simp only [lift,Pi.sub_apply,mul_sub]

theorem sub_pair {u v g : ℝ → Config n → ℝ}
    (i : MemLp (lift f u) 2 ((times T).prod volume))
    (j : MemLp (lift f v) 2 ((times T).prod volume))
    (k : MixedTest (times T) volume (lift f g)) :
    Compactness.timePair f (u-v) g =ᵐ[times T] Compactness.timePair f u g - Compactness.timePair f v g := by
  rw [lift_pair,sub_lift,lift_pair,lift_pair]
  filter_upwards [slices_l2 i,slices_l2 j,k.slices] with t hu hv hg
  simp only [pairAt,Pi.sub_apply,sub_mul]
  exact integral_sub (hu.integrable_mul hg) (hv.integrable_mul hg)

theorem StrongProfile.tests (r : StrongProfile f T Φ c) (h : Regular f a)
    (b : ∀ n N, Cap (times T) volume (lift f (Compactness.scaled f Φ n N)) B)
    (m : StrictMono σ) : TestsLimit f T Φ σ (traceProfile c) := by
  intro n g hg
  let U (N) := Compactness.scaled f Φ n N
  let C := traceProfile c n
  have y := trace_cap h T c n
  let D (N) := lift f (U N - C)
  have dm (N) : MemLp (D N) 2 ((times T).prod volume) := by
    unfold D
    rw [sub_lift]
    exact (b n N).l2.sub y.l2
  have z : WeakStarZero T (fun _ => volume) (fun N t x => D N (t,x)) := by
    refine weak_star_of_uniform_sq (.of_forall fun N => slices_l2 (dm N)) ?_
    have e (N t) : (∫ x, D N (t,x)^2) = ∫ x, (U N t x - C t x)^2 ∂law n (f t).prob :=
      lift_mass f (U N - C) t
    simp_rw [e]
    exact r n
  have t := (z (fun t x => lift f g (t,x)) hg.slices hg.norm (.of_forall fun N =>
    ((dm N).aestronglyMeasurable.mul hg.meas).integral_prod_right')).2
  have E (N) : (∫ t, pairAt volume (D N) (lift f g) t ∂times T) =
      (∫ t, Compactness.timePair f (U N) g t ∂times T) - ∫ t, Compactness.timePair f C g t ∂times T := by
    have i := (pairing (b n N) hg).1
    have j := (pairing y hg).1
    rw [← lift_pair] at i j
    rw [← integral_sub i j]
    unfold D
    rw [← lift_pair]
    exact integral_congr_ae (sub_pair (b n N).l2 y.l2 hg)
  have e := t.add_const (∫ t, Compactness.timePair f C g t ∂times T)
  rw [zero_add] at e
  exact (e.congr (fun N => (congrArg (· + _) (E N)).trans (sub_add_cancel _ _))).comp
    m.tendsto_atTop

theorem TestsLimit_unique
    (l : TestsLimit f T Φ σ v) (u : TestsLimit f T Φ σ (traceProfile c))
    (h : Regular f a) (kv : ∀ n, Cap (times T) volume (lift f (v n)) B)
    (sp : Rows.Spatial f T v) (n : ℕ) :
    ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] traceProfile c n t := by
  let D := v n - traceProfile c n
  have y := trace_cap h T c n
  have j : MemLp (lift f D) 2 ((times T).prod volume) := by
    unfold D
    rw [sub_lift]
    exact (kv n).l2.sub y.l2
  have k := mixed_l2 j
  have z := tendsto_nhds_unique (l n D k) (u n D k)
  have zero : (∫ t, mass volume (lift f D) t ∂times T) = 0 := by
    have i := (pairing (kv n) k).1
    have m := (pairing y k).1
    rw [← lift_pair] at i m
    have e : Compactness.timePair f D D = mass volume (lift f D) := by
      rw [lift_pair]
      funext t
      simp only [pairAt,mass,sq]
    rw [← e,integral_congr_ae (sub_pair (kv n).l2 y.l2 k)]
    simp only [Pi.sub_apply,integral_sub i m]
    exact sub_eq_zero.mpr z
  have ez := (integral_eq_zero_iff_of_nonneg
    (f := mass volume (lift f D)) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    j.integrable_sq.integral_prod_left).mp zero
  filter_upwards [ez,sp n] with t ht it
  rw [lift_mass] at ht
  have b : MemLp (D t) 2 (law n (f t).prob) := it.sub (memLp_const _)
  have a' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) b.integrable_sq).mp ht
  filter_upwards [a'] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

variable {γ M A : ℝ} {F : Ensemble} {k : ℕ} {φ : Velocity → ℝ}
open Duality

theorem physical_cap (T : ℝ) (f : Curve) (k : ℕ) (bp : 0 < A)
    {W : ∀ N, ℝ → Test (Config N)} {w : ∀ N, Test (Config N)}
    (d : IsDual γ T w W) (n N : ℕ)
    (m : AEStronglyMeasurable (lift f (Compactness.scaled f (physical k A W) n N))
      ((times T).prod volume)) :
    Cap (times T) volume (lift f (Compactness.scaled f (physical k A W) n N)) (A^k) := by
  have aux (t : ℝ) :=
    projected_control (ν := (f t).prob) (Φ := signed k A (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const)
      (physical_bound k bp _) (fun ρ x => by unfold signed; rw [(d N).1]) n
  refine ⟨m,ae_of_all _ fun t => lift_slice f _ _ (aux t).1 (aux t).2.1,
    ae_of_all _ fun t => ?_⟩
  rw [lift_mass]
  exact (aux t).2.2

/-- The limit of the constructed signed dual has a smooth representative
and a strong terminal trace in every spatial L² space. -/
theorem regular_limit (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < A) (b : ∀ v, |φ v| ≤ A) :
    ∃ (W : ∀ N, ℝ → Test (Config N)) (C : Levels), IsDual γ T (observable k d bp b) W ∧
      VariationalSolution γ T f a C ∧
      (∀ n, ContDiff ℝ ∞ (fun z : ℝ × Config n => C n z.1 z.2)) ∧
      (∀ n, Tendsto (fun N => ∫ x, (terminalScaled (f T).prob k φ n N x -
        C n T x)^2 ∂law n (f T).prob) atTop (𝓝 0)) ∧
      (∀ n, TendstoUniformlyOn (fun (N : ℕ) t =>
        ∫ x, (Compactness.scaled f (physical k A W) n N t x - C n t x)^2 ∂law n (f t).prob)
          (fun _ => 0) atTop (Icc 0 T)) ∧
      (∀ σ, StrictMono σ →
          TestsLimit f T (physical k A W) σ C ∧
          ∀ v : Levels, Rows.Spatial f T v → (∀ n, Cap (times T) volume (lift f (v n)) (A^k)) →
            TestsLimit f T (physical k A W) σ v →
              ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] C n t) := by
  obtain ⟨W,y,wm,r⟩ := realized_profile h sys info moment p hk d bp b
  have j : Integrable φ (f T).prob := (integrable_const A).mono'
    d.measurable.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b x))
  have g := (h.reference moment).toRegular
  refine ⟨W,traceProfile ((∫ v, φ v ∂(f T).prob)^k),y,trace_variational _ _ _ _ _,fun n => contDiff_const,
    strong_trace T f k j b,r,fun σ e => ?_⟩
  have l := r.tests g (fun n N => physical_cap T f k bp y n N
    (Version.lift_scaled g k A n N (W := W) (wm N))) e
  exact ⟨l,fun _ s i t => TestsLimit_unique t l g i s⟩

end KacLandau.Hierarchy
end
