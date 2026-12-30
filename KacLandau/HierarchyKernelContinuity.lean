import KacLandau.HierarchyProjectionField

/-! # Continuity of the ordered kernel contractions in Lemma 4.5

The same-level term has one contribution from each velocity slot.
In the higher-level term only the lower field varies. Neither argument
requires symmetry of the interaction kernel.
-/

noncomputable section
open MeasureTheory
namespace KacLandau.Hierarchy.Bridge

section Pairings
variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {μ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem section_lp {g : Z × X → ℝ} (a : MemLp g 2 (μ.prod ν)) :
    ∀ᵐ z ∂μ, MemLp (fun x => g (z,x)) 2 ν := by
  filter_upwards [a.integrable_sq.prod_right_ae,(a.integrable (by norm_num)).prod_right_ae]
    with z i j
  exact (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mpr i

private theorem weighted_contraction {V : Z → ℝ} {g h : Z × X → ℝ} (k : MemLp V 2 μ)
    (a : MemLp g 2 (μ.prod ν)) (b : MemLp h 2 (μ.prod ν))
    (i : Integrable (fun z => (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν)) μ) :
    Integrable (fun z => V z * (∫ x, g (z,x) * h (z,x) ∂ν)) μ ∧
    |∫ z, V z * (∫ x, g (z,x) * h (z,x) ∂ν) ∂μ| ≤
      √(∫ z, V z ^ 2 ∂μ) *
        √(∫ z, (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν) ∂μ) := by
  let C (z : Z) := ∫ x, g (z,x) * h (z,x) ∂ν
  have m : AEStronglyMeasurable C μ :=
    (a.integrable_mul b).integral_prod_left.aestronglyMeasurable
  have d : ∀ᵐ z ∂μ, C z^2 ≤ (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν) := by
    filter_upwards [section_lp a,section_lp b] with z gz hz
    have e := sq_of_abs (Frame.pairing_bound gz hz)
    rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at e
    exact e
  have j : Integrable (fun z => C z ^ 2) μ :=
    i.mono_nonneg (m.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) d
  have r := (memLp_two_iff_integrable_sq m).mpr j
  exact ⟨k.integrable_mul r,(Frame.pairing_bound k r).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_mono_ae j i d))
      (Real.sqrt_nonneg _))⟩

end Pairings

variable {n : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {V : Velocity × Velocity → ℝ} {u w : Config n → ℝ} {v : Config (n+2) → ℝ}

def sameRow (μ : Measure Velocity) (V : Velocity × Velocity → ℝ)
    (g h : Config (n+1) → ℝ) (z : Velocity × Velocity) :=
  V z * (∫ x, g (prependVelocity z.1 x) * h (prependVelocity z.2 x) ∂law n μ)

theorem same_mixed {g h : Config (n+1) → ℝ}
    (k : MemLp V 2 (μ.prod μ)) (a : MemLp g 2 (law (n+1) μ)) (b : MemLp h 2 (law (n+1) μ)) :
    Integrable (sameRow μ V g h) (μ.prod μ) ∧
    |∫ z, sameRow μ V g h z ∂μ.prod μ| ≤ rate μ V * (√(normSq μ g) * √(normSq μ h)) := by
  let B (c : Config (n+1) → ℝ) (z : Velocity) := ∫ x, c (prependVelocity z x)^2 ∂law n μ
  have j (c : Config (n+1) → ℝ) (r : MemLp c 2 (law (n+1) μ)) :
      Integrable (B c) μ ∧ (∫ z, B c z ∂μ) = normSq μ c := by
    have i : Integrable (fun z : Velocity × Config n => c (prependVelocity z.1 z.2)^2)
        (μ.prod (law n μ)) := (mp_insert μ n).integrable_comp_of_integrable r.integrable_sq
    exact ⟨i.integral_prod_left,(integral_prod _ i).symm.trans (mp_int (mp_insert μ n) r.integrable_sq)⟩
  have l : MemLp (fun z : (Velocity × Velocity) × Config n => g (prependVelocity z.1.1 z.2))
      2 ((μ.prod μ).prod (law n μ)) :=
    (a.comp_measurePreserving (mp_insert μ n)).comp_measurePreserving
      (measurePreserving_fst.prod (MeasurePreserving.id _))
  have r : MemLp (fun z : (Velocity × Velocity) × Config n => h (prependVelocity z.1.2 z.2))
      2 ((μ.prod μ).prod (law n μ)) :=
    (b.comp_measurePreserving (mp_insert μ n)).comp_measurePreserving
      (measurePreserving_snd.prod (MeasurePreserving.id _))
  have e := weighted_contraction k l r ((j _ a).1.mul_prod (j _ b).1)
  refine ⟨e.1,e.2.trans_eq ?_⟩
  change rate μ V * √(∫ z, B g z.1 * B h z.2 ∂μ.prod μ) = _
  rw [integral_prod_mul,(j _ a).2,(j _ b).2,Real.sqrt_mul
    (show 0 ≤ normSq μ g from integral_nonneg fun _ => sq_nonneg _)]

theorem same_pair_bound {g h : Config (n+1) → ℝ}
    (k : MemLp V 2 (μ.prod μ)) (a : MemLp g 2 (law (n+1) μ)) (b : MemLp h 2 (law (n+1) μ)) :
    |samePair μ V g h| ≤ rate μ V * (√(normSq μ g) * √(normSq μ h)) :=
  (same_mixed k a b).2

theorem higher_integrable (k : MemLp V 2 (μ.prod μ))
    (a : MemLp u 2 (law n μ)) (d : MemLp v 2 (law (n+2) μ)) :
    Integrable (fun z => V z * (∫ x, u x * v (prependVelocity z.1
      (prependVelocity z.2 x)) ∂law n μ)) (μ.prod μ) := by
  have g : MemLp (fun z : (Velocity × Velocity) × Config n => u z.2) 2
      ((μ.prod μ).prod (law n μ)) := a.comp_measurePreserving measurePreserving_snd
  have h := d.comp_measurePreserving (mp_insert_two μ n)
  exact (weighted_contraction k g h
    (h.integrable_sq.integral_prod_left.const_mul (normSq μ u))).1

theorem higher_diff (k : MemLp V 2 (μ.prod μ)) (a : MemLp u 2 (law n μ))
    (b : MemLp w 2 (law n μ)) (d : MemLp v 2 (law (n+2) μ)) :
    |higherLevel μ V u v - higherLevel μ V w v| ≤
      rate μ V * √(normSq μ v) * √(normSq μ (u - w)) := by
  have e : higherLevel μ V u v - higherLevel μ V w v = higherLevel μ V (u-w) v := by
    unfold higherLevel
    rw [← integral_sub (higher_integrable k a d) (higher_integrable k b d)]
    have h : MemLp (fun z : (Velocity × Velocity) × Config n =>
        v (prependVelocity z.1.1 (prependVelocity z.1.2 z.2))) 2 ((μ.prod μ).prod (law n μ)) :=
      d.comp_measurePreserving (mp_insert_two μ n)
    apply integral_congr_ae
    filter_upwards [section_lp h] with z hz
    let H (x : Config n) := v (prependVelocity z.1 (prependVelocity z.2 x))
    have i : Integrable (fun x => u x * H x) (law n μ) := a.integrable_mul hz
    have j : Integrable (fun x => w x * H x) (law n μ) := b.integrable_mul hz
    change V z * (∫ x, u x * H x ∂law n μ) - V z * (∫ x, w x * H x ∂law n μ) =
      V z * (∫ x, (u - w) x * H x ∂law n μ)
    simp only [Pi.sub_apply,sub_mul,integral_sub i j,mul_sub]
  rw [e]
  refine (higherLevel_bound k (a.sub b) d).trans_eq ?_
  rw [Real.sqrt_mul (show 0 ≤ normSq μ (u-w) from integral_nonneg fun _ => sq_nonneg _)]
  ring

private theorem same_split {g h : Config (n+1) → ℝ}
    (k : MemLp V 2 (μ.prod μ)) (a : MemLp g 2 (law (n+1) μ)) (b : MemLp h 2 (law (n+1) μ)) :
    sameLevel μ V g - sameLevel μ V h =
      (∫ z, sameRow μ V (g-h) g z ∂μ.prod μ) +
      (∫ z, sameRow μ V h (g-h) z ∂μ.prod μ) := by
  change (∫ z, sameRow μ V g g z ∂μ.prod μ) - (∫ z, sameRow μ V h h z ∂μ.prod μ) = _
  rw [← integral_sub (same_mixed k a a).1 (same_mixed k b b).1,
      ← integral_add (same_mixed k (a.sub b) a).1 (same_mixed k b (a.sub b)).1]
  let S (f : Config (n+1) → ℝ) (z : Velocity) (x : Config n) := f (prependVelocity z x)
  have j (f : Config (n+1) → ℝ) (hf : MemLp f 2 (law (n+1) μ)) :
      ∀ᵐ z ∂μ.prod μ, MemLp (S f z.1) 2 (law n μ) ∧ MemLp (S f z.2) 2 (law n μ) := by
    have e : ∀ᵐ r ∂μ, MemLp (S f r) 2 (law n μ) :=
      section_lp (hf.comp_measurePreserving (mp_insert μ n))
    exact (measurePreserving_fst.quasiMeasurePreserving.ae e).and
      (measurePreserving_snd.quasiMeasurePreserving.ae e)
  apply integral_congr_ae
  filter_upwards [j _ a,j _ b] with z r s
  have i : Integrable (fun x => g (prependVelocity z.1 x) * g (prependVelocity z.2 x))
      (law n μ) := r.1.integrable_mul r.2
  have m : Integrable (fun x => h (prependVelocity z.1 x) * g (prependVelocity z.2 x))
      (law n μ) := s.1.integrable_mul r.2
  have l : Integrable (fun x => h (prependVelocity z.1 x) * h (prependVelocity z.2 x))
      (law n μ) := s.1.integrable_mul s.2
  simp only [sameRow,Pi.sub_apply,sub_mul,mul_sub,integral_sub i m,integral_sub m l]
  ring

theorem same_diff (k : MemLp V 2 (μ.prod μ)) (a : MemLp u 2 (law n μ))
    (b : MemLp w 2 (law n μ)) :
    |sameLevel μ V u - sameLevel μ V w| ≤
      rate μ V * (√(normSq μ u) + √(normSq μ w)) * √(normSq μ (u - w)) := by
  cases n with
  | zero =>
    rw [sameLevel,sameLevel,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  | succ n =>
    rw [same_split k a b]
    refine (abs_add_le _ _).trans ((add_le_add (same_mixed k (a.sub b) a).2
      (same_mixed k b (a.sub b)).2).trans_eq ?_)
    ring

end KacLandau.Hierarchy.Bridge
end
