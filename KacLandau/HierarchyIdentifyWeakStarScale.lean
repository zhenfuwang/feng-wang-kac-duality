import KacLandau.HierarchyIdentifyWeakStarLimit

/-! # Both normalizations of the rescaled correlations -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


open Duality
variable {U V : ℕ → ℝ → Config n → ℝ} {c : ℕ → ℝ} {L : ℝ}

theorem change_scale (w : WeakStarZero T (fun t => law n (f t).prob) U)
    (z : Tendsto c atTop (𝓝 L))
    (e : ∀ᶠ N in atTop, c N ≠ 0 ∧ ∀ t x, V N t x = c N * U N t x) :
    WeakStarZero T (fun t => law n (f t).prob) V := by
  intro G g i m
  have y : ∀ᶠ N in atTop, c N ≠ 0 ∧ Compactness.timePair f (V N) G =
      fun t => c N * Compactness.timePair f (U N) G t := by
    filter_upwards [e] with N h
    exact ⟨h.1,funext fun t => by simp only [Compactness.timePair,h.2,mul_assoc,
      integral_const_mul]⟩
  have j : ∀ᶠ N in atTop, AEStronglyMeasurable (Compactness.timePair f (U N) G) (times T) := by
    filter_upwards [m,y] with N hm h
    change AEStronglyMeasurable (Compactness.timePair f (V N) G) (times T) at hm
    refine (aestronglyMeasurable_const (b := (c N)⁻¹) |>.mul hm).congr (ae_of_all _ fun t => ?_)
    simp only [h.2,Pi.mul_apply,inv_mul_cancel_left₀ h.1]
  obtain ⟨l,r⟩ := w G g i j
  refine ⟨?_,?_⟩
  · filter_upwards [l,y] with N hl h
    change Integrable (Compactness.timePair f (V N) G) (times T)
    rw [h.2]
    exact hl.integrable.const_mul _
  have d := z.mul r
  rw [mul_zero] at d
  refine d.congr' ?_
  filter_upwards [y] with N h
  change c N * (∫ t, Compactness.timePair f (U N) G t ∂times T) =
    ∫ t, Compactness.timePair f (V N) G t ∂times T
  rw [h.2,integral_const_mul]

theorem projected_correlation [Nonempty (Fin n)] {N : ℕ} (h : n ≤ N)
    (μ : Measure Velocity) (F : Config N → ℝ) (x : Config n) :
    Compactness.projected μ F n x = correlation n μ F x := by
  have e : Compactness.extend N x ∘ Fin.castLE h = x := by
    funext j
    simp [Compactness.extend]
  rw [correlation,dite_eq_left h,Compactness.projected,dite_eq_left h,
    ← Cluster.restricted_comp μ F (Fin.castLE_injective h) (Compactness.extend N x),e]

theorem power_scale [Nonempty (Fin n)] {Φ : Family}
    (w : WeakStarZero T (fun t => law n (f t).prob) (Compactness.scaled f Φ n)) :
    WeakStarZero T (fun t => law n (f t).prob)
      (fun N t x => √((N:ℝ)^n) * correlation n (f t).prob (Φ N t) x) := by
  refine change_scale w (factor_limit n).sqrt ?_
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with N h k
  have p : 0 < (N:ℝ) := by exact_mod_cast k
  have q : 0 < (N.choose n:ℝ) := by exact_mod_cast Nat.choose_pos h
  constructor
  · unfold Compactness.factor
    positivity
  intro t x
  simp only [Compactness.factor,Real.sqrt_div (show 0 ≤ (N:ℝ)^n by positivity),
    Compactness.scaled,projected_correlation h,Scaling.weight]
  rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr q).ne']

theorem first_scale {Φ : Family}
    (w : WeakStarZero T (fun t => law 1 (f t).prob) (Compactness.scaled f Φ 1)) :
    WeakStarZero T (fun t => law 1 (f t).prob)
      (fun N t => correlation 1 (f t).prob (Φ N t)) := by
  have r : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine change_scale (power_scale w) r.inv_tendsto_atTop ?_
  filter_upwards [eventually_ge_atTop 1] with N h
  have p : 0 < (N:ℝ) := by exact_mod_cast h
  simp only [Pi.inv_apply,pow_one,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr p).ne']
  exact ⟨by positivity,fun _ _ => trivial⟩

theorem second_scale {Φ : Family}
    (w : WeakStarZero T (fun t => law 2 (f t).prob) (Compactness.scaled f Φ 2)) :
    WeakStarZero T (fun t => law 2 (f t).prob)
      (fun N t x => (N:ℝ) * correlation 2 (f t).prob (Φ N t) x) := by
  simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using power_scale w

end KacLandau.Hierarchy.Exchange.Identify
end
