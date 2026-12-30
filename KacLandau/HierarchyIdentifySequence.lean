import KacLandau.HierarchyIdentifyLimit
import KacLandau.HierarchyDirectSign

/-! # Weak convergence of the entire sequence by uniqueness of the physical hierarchy -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


theorem profile_of_positive {C : ℝ}
    (z : ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (m : ∀ r, Rows.Joint (v r)) (b : Physical.Uniform f T v A)
    (r : Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) C) :
    ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] traceProfile C n t := by
  have cap := b.cap (h.reference mom).toRegular m
  have sp := b.spatial
  rintro (_|n)
  · have zero : ∀ᵐ t ∂volume.restrict (Ioc 0 T), zerothRate γ f a v t = 0 := by
      filter_upwards [(interaction_control h info mom tp).2,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp 2),
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (z 2 (by decide))] with t k i ht
      have x : normSq (f t).prob (v 2 t) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ht] with a ha
        simp [ha]
      have l := higherLevel_bound (n := 0) k (memLp_const (1:ℝ)) i
      simp only [x,mul_zero,Real.sqrt_zero,abs_nonpos_iff] at l
      rw [zerothRate,l,mul_zero]
    have j : IntervalIntegrable (zerothRate γ f a v) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le tp.le]
      exact (integrable_zero _ _ _).congr (EventuallyEq.symm zero)
    filter_upwards [r.recover tp (zeroth_integrable tp (m 0) cap) j,
      ae_restrict_mem measurableSet_Icc] with t e ht
    refine ae_of_all _ fun x => ?_
    rw [Subsingleton.elim x (0:Config 0)]
    change v 0 t 0 = C
    rw [e,Trace.version,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2,
      integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc ht.1 le_rfl) zero),neg_zero,add_zero]
  exact z (n+1) (Nat.succ_pos _)

open Duality
variable {φ : Velocity → ℝ} {B : ℝ}

/-- Each subsequence has a further subsequence converging against *all* mixed tests.
Uniqueness fixes every level, including the mean, independently of the subsequence. -/
theorem weak_convergence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      (∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) (B^k)) ∧
      TestsLimit f T (physical k B W) id (traceProfile ((∫ x, φ x ∂(f T).prob)^k)) := by
  obtain ⟨W,y,fc,d⟩ := extracted h info mom tp k c bp bd
  refine ⟨W,y,fc,fun n g i => ?_⟩
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,q⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,_,w,_,m,_,sym,b,D,r,loc⟩ := d ψ e
  have z := Physical.Direct.local_vanish D h info mom tp m b sym loc
  have L := profile_of_positive z h info mom tp m b r
  have u := tests_congr w (fun z => (L z).mono fun _ ht => ht.symm) n g i
  obtain ⟨a,ha⟩ := (u.eventually_mem hs).exists
  exact q (θ a) ha

theorem positive_convergence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      ∀ n, 0 < n → ∀ g : ℝ → Config n → ℝ, MixedTest (times T) volume (lift f g) →
        Tendsto (fun N => ∫ t, Compactness.timePair f
          (Compactness.scaled f (physical k B W) n N) g t ∂times T) atTop (𝓝 0) := by
  obtain ⟨W,y,_,u⟩ := weak_convergence h info mom tp k c bp bd
  refine ⟨W,y,fun n hn g i => ?_⟩
  simpa only [id,Compactness.timePair,traceProfile,ite_eq_right hn.ne',zero_mul,integral_zero]
    using u n g i

open scoped ContDiff

/-- Every admissible mixed-test cluster point has the same smooth representative.
The terminal statement concerns the actual rescaled final data. -/
theorem representative (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ (W : ∀ N, ℝ → Test (Config N)) (C : Levels), IsDual γ T (observable k c bp bd) W ∧
      VariationalSolution γ T f a C ∧ Trace.Integrated γ T f a C ∧
      (∀ n, ContDiff ℝ ∞ (fun z : ℝ × Config n => C n z.1 z.2)) ∧
      (∀ n, Tendsto (fun N => ∫ x, (terminalScaled (f T).prob k φ n N x -
        C n T x)^2 ∂law n (f T).prob) atTop (𝓝 0)) ∧
      ∀ σ, StrictMono σ → TestsLimit f T (physical k B W) σ C ∧
          ∀ v : Levels, Rows.Spatial f T v → (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) →
            TestsLimit f T (physical k B W) σ v →
              ∀ n, ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] C n t := by
  obtain ⟨W,y,_,w⟩ := weak_convergence h info mom tp k c bp bd
  have j : Integrable φ (f T).prob := (integrable_const B).mono'
    c.measurable.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (bd x))
  let C := traceProfile ((∫ x, φ x ∂(f T).prob)^k)
  refine ⟨W,C,y,trace_variational _ _ _ _ _,trace_integrated _ _ _ _ _,fun _ => contDiff_const,
    strong_trace T f k j bd,fun σ e => ?_⟩
  have l : TestsLimit f T (physical k B W) σ C := fun n g i => (w n g i).comp e.tendsto_atTop
  exact ⟨l,fun _ sp cap u => TestsLimit_unique u l (h.reference mom).toRegular cap sp⟩

open Scaling Rows

/-- The fourteen rescaled integral terms vanish along the whole sequence,
using only the finite hierarchy and its distributional uniqueness theorem. -/
theorem fourteen (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (d : Continuous φ) (bp : 0 < A) (b : ∀ x, |φ x| ≤ A) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      (∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k A W) m N)) (A^k)) ∧
      TestsLimit f T (physical k A W) id (traceProfile ((∫ x, φ x ∂(f T).prob)^k)) ∧
      ∀ (R : ℕ) (p q : Fin R) (s : Labels R), p ∉ s → q ∉ s → p ≠ q →
        ∀ U : ℝ → Config R → ℝ, SmoothTest U → ∀ l : Term,
          let J := Rows.adjoint γ f a p q U
          Tendsto (fun N => rescale s.card N
            (termsOf p q s (spatialTable f T J (unscaled f (physical k A W) N))) l) atTop (𝓝 0) := by
  obtain ⟨W,y,fc,w⟩ := weak_convergence h info moment z k d bp b
  refine ⟨W,y,fc,w,fun R p q s hp hq e U u l => ?_⟩
  have m : ∀ N, Slices T (unscaled f (physical k A W) N) := by
    intro N n
    refine ae_of_all _ fun t => Rows.projected_slice (f t).prob (g := signed k A (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ n
    intro ρ x
    unfold signed
    rw [(y N).1]
  have v (c : ℝ) : Slices T (traceProfile c) := fun n => ae_of_all _ fun _ =>
    ⟨measurable_const,⟨|if n = 0 then c else 0|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩
  have j := adjoint_terms h info moment z hp hq e w (v _) m u l
  dsimp only [id] at j
  rw [adjoint_zero] at j
  exact j

end KacLandau.Hierarchy.Exchange.Identify
end
