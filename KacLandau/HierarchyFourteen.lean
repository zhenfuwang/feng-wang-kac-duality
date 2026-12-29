import KacLandau.HierarchySingular

/-! # The fourteen integrals after integration by parts

The ordered kernel and the time score are tested against bounded
multipliers on the common configuration space. For the differential
terms the multiplier of the pair ratio is separated from the terms
where a derivative falls on the test. The latter are measured after
projection onto the actual set of active variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Scaling Compactness

variable {R : ℕ} {T M γ : ℝ} {f : Curve} {a : ScalarField}
  {p q : Fin R} {s : Labels R} {Φ : Family} {σ : ℕ → ℕ} {v : Levels}

theorem square_of_bound {J : ℝ → Config R → ℝ} (h : Regular f a) (m : Joint J)
    (i : ∀ᵐ t ∂volume.restrict (Ioc 0 T), MemLp (J t) 2 (law R (f t).prob))
    {B : ℝ → ℝ} (b : IntegrableOn B (Ioc 0 T))
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x, J t x ^ 2 ∂law R (f t).prob) ≤ B t) :
    Square f T J := by
  have y := mass_meas (lift_meas (T := T) h m)
  rw [show mass volume (lift f J) = _ from funext (lift_mass f J)] at y
  exact ⟨m,i,b.mono_nonneg y (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) e⟩

theorem Square.times {J U : ℝ → Config R → ℝ} (b : Square f T J)
    (h : Regular f a) (m : Joint U) {C : ℝ} (e : ∀ t, 0 < t → ∀ x, |U t x| ≤ C) :
    Square f T (fun t x => U t x * J t x) := by
  have d : Joint (fun t x => U t x * J t x) := by
    have y := b.meas
    unfold Joint at *
    exact m.mul y
  have r : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      MemLp (fun x => U t x * J t x) 2 (law R (f t).prob) ∧
      (∫ x, (U t x * J t x)^2 ∂law R (f t).prob) ≤
        C ^ 2 * (∫ x, J t x ^ 2 ∂law R (f t).prob) := by
    filter_upwards [b.spatial,ae_restrict_mem measurableSet_Ioc] with t ht et
    have l (x : Config R) : (U t x * J t x)^2 ≤ C^2 * J t x ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        ((e t et.1 x).trans (le_abs_self _))) (sq_nonneg _)
    have a' := (d.at_time et.1).aestronglyMeasurable (μ := law R (f t).prob)
    have k := ht.integrable_sq.const_mul (C^2)
    have j := k.mono_nonneg (a'.aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ l)
    exact ⟨(memLp_two_iff_integrable_sq a').mpr j,
      (integral_mono j k l).trans_eq (integral_const_mul _ _)⟩
  exact square_of_bound h d (r.mono fun _ ht => ht.1) (b.time.const_mul (C^2))
    (r.mono fun _ ht => ht.2)

abbrev Weights (R : ℕ) := Kind R → ℝ → Config R → ℝ

def projectedFields (f : Curve) (J : Weights R) : Fields R :=
  fun k u => avg f u (J k)

def spatialTable (f : Curve) (T : ℝ) (J : Weights R) (v : Levels) : Data R :=
  fun k u => ∫ t in Icc 0 T, ∫ x, v u.card t (x ∘ slot u) * J k t x ∂law R (f t).prob

def Spatial (f : Curve) (T : ℝ) (v : Levels) : Prop :=
  ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (v n t) 2 (law n (f t).prob)

theorem table_eq {J : Weights R} (j : ∀ k, Square f T (J k)) (l : Spatial f T v) :
    table f T (projectedFields f J) v = spatialTable f T J v := by
  funext k u
  have m := (j k).spatial
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at m
  apply integral_congr_ae
  filter_upwards [m,l u.card] with t ht it
  exact project_pair u ht it

theorem unscaled_spatial {B : ℝ} (f : Curve) (T : ℝ) {N : ℕ}
    (d : ∀ᵐ t ∂volume.restrict (Icc 0 T), Measurable (Φ N t) ∧
      (∀ x, |Φ N t x| ≤ B) ∧ ∀ (ρ : Perm N) x, Φ N t (x ∘ ρ) = Φ N t x) :
    Spatial f T (unscaled f Φ N) := by
  intro n
  filter_upwards [d] with t ht
  by_cases e : n ≤ N
  · have k := (projected_control (ν := (f t).prob) ht.1 ht.2.1 ht.2.2 n).2.1
    have l := k.const_mul (Scaling.weight N n)⁻¹
    simpa only [unscaled,← mul_assoc,inv_mul_cancel₀ (weight_pos e).ne',one_mul] using l
  change MemLp (fun x => projected (f t).prob (Φ N t) n x) 2 _
  simp only [projected,e,↓reduceDIte]
  exact memLp_const _

theorem integrated_terms (h : Regular f a) (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (w : TestsLimit f T Φ σ v) (v₂ : Spatial f T v)
    (m : ∀ N, Spatial f T (unscaled f Φ N))
    {J : Weights R} (j : ∀ k, Square f T (J k)) (i : Term) :
    Tendsto (fun l => rescale s.card (σ l)
      (termsOf p q s (spatialTable f T J (unscaled f Φ (σ l)))) i) atTop
        (𝓝 (termsOf p q s (spatialTable f T J v) i)) := by
  have g : Admissible f T (projectedFields f J) := fun k u => ((j k).avg h u).mixed h
  have e := term_limit hp hq d w g i
  simp_rw [table_eq j v₂,table_eq j (m _)] at e
  exact e

/-- All three singular weights with arbitrary bounded test factors.
This includes all terms without differentiated tests. -/
theorem singular_terms (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (z : 0 < T)
    (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (w : TestsLimit f T Φ σ v) (v₂ : Spatial f T v) (m : ∀ N, Spatial f T (unscaled f Φ N))
    {U : Weights R} (me : ∀ k, Joint (U k)) {C : ℝ}
    (bd : ∀ k t, 0 < t → ∀ x, |U k t x| ≤ C) (i : Term) :
    let J : Weights R := fun k t x => U k t x * weightField γ f a p q k t x
    Tendsto (fun l => rescale s.card (σ l)
      (termsOf p q s (spatialTable f T J (unscaled f Φ (σ l)))) i) atTop
        (𝓝 (termsOf p q s (spatialTable f T J v) i)) := by
  intro J
  have r := (h.reference moment).toRegular
  exact integrated_terms r hp hq d w v₂ m (J := J)
    (fun k => (weights h info moment z d k).times r (me k) (bd k)) i

end KacLandau.Hierarchy.Rows
end
