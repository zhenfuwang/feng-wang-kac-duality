import KacLandau.HierarchyPatchGradient

/-! # Reducing energy uniqueness to spatial approximation

The hypotheses on a sequence of spatial systems are nonsingularity,
density along the field and control of the negative part of the
discrepancy between two spatial forms. No time derivative or
energy identity for the field is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ T A M : ℝ} {n : ℕ} {f : Curve} {a : ScalarField} {v : Levels}

structure System (f : Curve) (T : ℝ) (n : ℕ) where
  δ : ℕ → ℝ
  m : ℕ → ℕ
  starts : Tendsto δ atTop (𝓝 0)
  positive : ∀ i, 0 < δ i
  lt : ∀ i, δ i < T
  tests : ∀ i, Fin (m i) → Window f (δ i) T n

namespace System
variable (D : System f T n) (l : LocalLimit γ T f a v n)

def frames (i : ℕ) : Frame γ (D.δ i) T f a v n (D.m i) :=
  (l.frame (D.positive i) (D.lt i) (D.tests i)).choose

theorem frame_tests (i : ℕ) : (D.frames l i).u = D.tests i :=
  (l.frame (D.positive i) (D.lt i) (D.tests i)).choose_spec

def cost (i : ℕ) := (D.frames l i).loss (D.frames l i).coeff

def error (i : ℕ) := (D.frames l i).distanceSq (D.frames l i).coeff

structure Approximates : Prop where
  nonsingular : ∀ i, ∀ t ∈ Icc (D.δ i) T, ((D.frames l i).gram t).det ≠ 0
  integrable : ∀ i, IntegrableOn (D.cost l i) (Ioc (D.δ i) T)
  consistent : Tendsto (fun i => ∫ s in Ioc (D.δ i) T, D.cost l i s) atTop (𝓝 0)
  dense : ∀ᵐ t ∂times T, Tendsto (fun i => D.error l i t) atTop (𝓝 0)

theorem tail (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (cap : ∀ n, Cap (times T) volume (lift f (v n)) A) (p : D.Approximates l) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      levelEnergy f v n t ≤ ∫ r in Ioc t T, budget γ f a v n r := by
  obtain ⟨_,_,r⟩ := (h.reference mom).horizon mom T
  have g (i) : ∀ᵐ t ∂volume.restrict (Ioc (D.δ i) T),
      FiniteGradient γ (f t).prob
        (spatialGradient ((D.frames l i).sol (D.frames l i).coeff t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (D.frames l i).finite _ r.ref.toRegular (Ioc_subset_Icc_self ht)
      (r.slice ⟨(D.positive i).le.trans ht.1.le,ht.2⟩)
  have q (i) := (D.frames l i).projected_estimate _ h info mom sp cap
    ((D.frames l i).projection (h.reference mom).toRegular (p.nonsingular i))
    (g i) (p.integrable i)
  have e : ∀ᵐ t ∂volume, ∀ i, t ∈ Icc (D.δ i) T →
      levelEnergy f v n t ≤ (∫ r in Ioc t T, budget γ f a v n r) +
        2 * (∫ r in Ioc (D.δ i) T, D.cost l i r) + D.error l i t :=
    ae_all_iff.mpr fun i => (ae_restrict_iff' measurableSet_Icc).mp (q i)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae e,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self p.dense] with t ht u d
  have z := ((tendsto_const_nhds (x := ∫ r in Ioc t T, budget γ f a v n r)).add
    (p.consistent.const_mul 2)).add d
  simp only [mul_zero,add_zero] at z
  refine ge_of_tendsto z ?_
  filter_upwards [D.starts.eventually (gt_mem_nhds ht.1)] with i hi
  exact u i ⟨le_of_lt hi,ht.2⟩

end System

def positiveEnergy (f : Curve) (v : Levels) (n : ℕ) (t : ℝ) :=
  if n = 0 then 0 else levelEnergy f v n t

theorem vanish_of_growth {Λ : ℝ → ℝ} (j : IntegrableOn Λ (Ioc 0 T))
    (p : ∀ t ∈ Ioc 0 T, 0 ≤ Λ t)
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (tail : ∀ n, 0 < n → ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ≤
      ∫ r in Ioc t T, growthCost Λ (levelEnergy f v) n r) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  let E := positiveEnergy f v
  let L := Λ
  have b (n) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), E n t ∈ Icc 0 (A^2) := by
    filter_upwards [cap_bound cap n] with t ht
    by_cases e : n = 0
    · simp [E,positiveEnergy,e,sq_nonneg]
    simpa [E,positiveEnergy,e] using ht
  have i (n) : IntegrableOn (growthCost L E n) (Ioc 0 T) := by
    by_cases e : n = 0
    · subst n
      have m : AEStronglyMeasurable (levelEnergy f v 2) (volume.restrict (Ioc 0 T)) := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (mass_meas (cap 2).meas).congr (ae_of_all _ (lift_mass f (v 2)))
      have r : growthCost L E 0 = fun t => L t * (2 * levelEnergy f v 2 t) := by
        funext t
        simp [growthCost,E,positiveEnergy]
      rw [r]
      refine j.integrable.mul_bdd (m.const_mul 2) (c := 2*A^2) ?_
      filter_upwards [cap_bound cap 2] with t ht
      change ‖2 * levelEnergy f v 2 t‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
      exact mul_le_mul_of_nonneg_left ht.2 (by norm_num)
    have r : growthCost L E n = growthCost Λ (levelEnergy f v) n := by
      funext t
      simp [growthCost,E,positiveEnergy,e,L]
    rw [r]
    exact cost_integrable cap j n
  have e (n) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), E n t ≤
      ∫ r in Ioc t T, growthCost L E n r := by
    by_cases hn : n = 0
    · subst n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change (if (0:ℕ) = 0 then (0:ℝ) else levelEnergy f v 0 t) ≤ _
      simp only [↓reduceIte]
      apply integral_nonneg_of_ae
      have sub := Ioc_subset_Ioc ht.1.le (show T ≤ T from le_rfl)
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset sub (b 0),
        ae_restrict_of_ae_restrict_of_subset sub (b (0+2))] with r hr x y
      exact mul_nonneg (p r (sub hr)) (add_nonneg (mul_nonneg (by positivity) x.1)
        (mul_nonneg (by positivity) y.1))
    simpa [growthCost,E,positiveEnergy,hn,L] using tail n (Nat.pos_of_ne_zero hn)
  have z := measurable_energy_uniqueness (sq_nonneg A) b p j i e
  intro n hn
  have w := z n
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at w
  filter_upwards [w,sp n] with t ht it
  simp only [E,positiveEnergy,hn.ne',↓reduceIte,levelEnergy,normSq] at ht
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) it.integrable_sq).mp ht).mono
    fun _ hx => sq_eq_zero_iff.mp hx

theorem vanish_of_tail (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (tail : ∀ n, 0 < n → ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ≤
      ∫ r in Ioc t T, budget γ f a v n r) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 :=
  vanish_of_growth (interaction_control h info mom tp).1 (fun _ _ => Real.sqrt_nonneg _) sp cap tail

theorem vanish_of_approximation (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (l : ∀ n, 0 < n → LocalLimit γ T f a v n)
    (approx : ∀ n, ∀ hn : 0 < n, ∃ D : System f T n, D.Approximates (l n hn)) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  refine vanish_of_tail h info mom tp sp cap fun n hn => ?_
  obtain ⟨D,q⟩ := approx n hn
  exact D.tail _ h info mom sp cap q

end KacLandau.Hierarchy.Bridge
end
