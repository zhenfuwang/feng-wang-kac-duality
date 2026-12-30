import KacLandau.HierarchyIdentifyWeakStarBound

/-! # Weak-star convergence for tests with measurable scalar pairings -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


namespace ScalarPair
variable {F G H : ℝ → Config n → ℝ} {U : ℕ → ℝ → Config n → ℝ} {B : ℝ}


theorem trial_of_meas (b : Cap (times T) volume (lift f H) B)
    (j : ∀ᵐ t ∂times T, MemLp (H t) 2 (law n (f t).prob))
    (g : ∀ᵐ t ∂times T, MemLp (G t) 2 (law n (f t).prob))
    (i : Integrable (size f G) (times T))
    (m : AEStronglyMeasurable (Compactness.timePair f H G) (times T)) :
    Trial f T G H B := by
  refine ⟨b,j,(i.const_mul |B|).mono' m ?_⟩
  filter_upwards [j,g,b.bound] with t v w h
  rw [lift_mass] at h
  have p := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at p
  rw [Real.norm_eq_abs]
  exact (pairing_bound v w).trans (mul_le_mul_of_nonneg_right p (Real.sqrt_nonneg _))

/-- The scalar-pairing definition need not give a jointly measurable test.
Maximize a linear pairing minus a quadratic penalty. Each bounded trial function
can be tested after multiplication by the spatial norm of the scalar test. -/
theorem extension (b : ∀ N, Cap (times T) volume (lift f (U N)) B)
    (j : ∀ N, ∀ᵐ t ∂times T, MemLp (U N t) 2 (law n (f t).prob))
    (m : ∀ F : ℝ → Config n → ℝ, MixedTest (times T) volume (lift f F) →
      Tendsto (fun N => ∫ t, Compactness.timePair f (U N) F t ∂times T) atTop (𝓝 0)) :
    WeakStarZero T (fun t => law n (f t).prob) U := by
  intro G g i w
  change Integrable (size f G) (times T) at i
  have p : ∀ᶠ N in atTop, Trial f T G (U N) B := by
    filter_upwards [w] with N r
    exact trial_of_meas (b N) (j N) g i r
  refine ⟨p.mono (fun _ v => v.pairing),Metric.tendsto_nhds.mpr ?_⟩
  intro ε e
  let S := {y : ℝ | ∃ (F : ℝ → Config n → ℝ) (A : ℝ), Trial f T G F A ∧ value f T G F = y}
  have h : BddAbove S := by
    refine ⟨∫ t, size f G t ∂times T,?_⟩
    rintro _ ⟨F,A,u,rfl⟩
    exact u.upper g i
  have a : S.Nonempty := by
    obtain ⟨N,r⟩ := p.exists
    exact ⟨_,_,_,r,rfl⟩
  obtain ⟨d,dp,le⟩ := exists_pos_mul_lt (show 0 < ε/4 by positivity)
    ((∫ t, size f G t ∂times T)*B^2)
  obtain ⟨_,⟨F,A,v,rfl⟩,hv⟩ := exists_lt_of_lt_csSup a
    (sub_lt_self _ (show 0 < d*ε/4 from by positivity))
  have z := Metric.tendsto_nhds.mp (m _ (v.mixed i)) (ε/8) (by positivity)
  filter_upwards [p,z] with N u w
  have q (c : ℝ) := (v.increment u g i c).trans (le_csSup h ⟨_,_,v.add u g c,rfl⟩)
  change dist (∫ t, Compactness.timePair f (U N) G t ∂times T) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_lt] at w ⊢
  constructor <;> apply lt_of_mul_lt_mul_left _ dp.le
  · linarith only [q (-d),hv,mul_lt_mul_of_pos_left le dp,
      mul_lt_mul_of_pos_left w.1 dp,mul_pos dp e]
  linarith only [q d,hv,mul_lt_mul_of_pos_left le dp,mul_lt_mul_of_pos_left w.2 dp,mul_pos dp e]

end ScalarPair

end KacLandau.Hierarchy.Exchange.Identify
end
