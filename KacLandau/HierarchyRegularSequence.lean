import KacLandau.HierarchyRegularEndpoint

/-!
# Joint compactness and terminal identification

The compactness argument keeps the measurable representatives chosen
by Hilbert space extraction. The local terminal equation suffices at
each positive level. The final specialization uses the signed dual
profile already identified by concentration.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy
open Duality Compactness

variable {γ T M B A : ℝ} {f : Curve} {a : ScalarField} {k n : ℕ}
  {φ : Velocity → ℝ} {W : ∀ N, ℝ → Test (Config N)} {F : Ensemble}

theorem joint_sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (p : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ v, |φ v| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (fields : ∀ m, 0 < m → Bridge.FieldsFor γ T f a W k B id m)
    (tests : JointRepresentatives γ T f a (physical k B W) A) (pn : 0 < n)
    (g : ℝ → Config n → ℝ) (i : MixedTest (times T) volume (lift f g)) :
    Tendsto (fun N => ∫ t, Compactness.timePair f (Compactness.scaled f (physical k B W) n N) g t ∂times T)
      atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,y⟩ := extraction_of_frequently_atTop j
  have reg := (h.reference moment).toRegular
  obtain ⟨θ,v,q,sp,_,vc,d⟩ := joint_extraction reg
    (fun m j => Compactness.scaled f (physical k B W) m (ψ j)) (fun m j => cap m (ψ j))
  have w : TestsLimit f T (physical k B W) (ψ ∘ θ) v := d
  obtain ⟨C,u,j,eq⟩ := tests _ (e.comp q) v sp vc w
  have b : ∀ m, ∀ᵐ t ∂times T, MemLp (v m t) 2 (law m (f t).prob) ∧
      levelEnergy f v m t ≤ A^2 := by
    intro m
    filter_upwards [sp m,(vc m).bound] with t ht bt
    rw [lift_mass] at bt
    exact ⟨ht,bt⟩
  have cb := Bridge.bounded_of_representative reg u j b eq
  have bound : ∃ D : ℝ, ∀ m, ∀ᵐ t ∂times T, levelEnergy f C m t ≤ D := by
    refine ⟨A^2,fun m => ?_⟩
    filter_upwards [b m,eq m] with t ht et
    exact (integral_congr_ae (et.pow_const 2)).trans_le ht.2
  have zero := positive_levels h info moment p (u.balance reg p) bound
    (fun m hm => Bridge.endpoint p reg h.lower h.upper c bp bd dual (e.comp q)
      (Bridge.tests_congr w eq) cb cap u hm (fields m hm))
  have a0 : (∫ t, Compactness.timePair f (v n) g t ∂times T) = 0 := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := times T)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,eq n] with t ht et
    unfold Compactness.timePair
    rw [← integral_zero (Config n) ℝ (μ := law n (f t).prob)]
    refine integral_congr_ae ?_
    filter_upwards [et.symm.trans (zero t ht n pn)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have a' := d n g i
  rw [a0] at a'
  obtain ⟨l,hl⟩ := (a'.eventually_mem hs).exists
  exact y (θ l) hl

theorem realized_sequence (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (hk : 0 < k) (d : Continuous φ) (bp : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k d bp b) W ∧
      (∀ N, Measurable (fun z : ℝ × Config N => W N (min z.1 T) z.2)) ∧
      (∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) (B^k)) ∧
      JointRepresentatives γ T f a (physical k B W) (B^k) ∧
      ((∀ m, 0 < m → Bridge.FieldsFor γ T f a W k B id m) →
        ∀ n, 0 < n → ∀ g : ℝ → Config n → ℝ, MixedTest (times T) volume (lift f g) →
          Tendsto (fun N => ∫ t, Compactness.timePair f
            (Compactness.scaled f (physical k B W) n N) g t ∂times T) atTop (𝓝 0)) := by
  obtain ⟨W,y,wm,r⟩ := realized_profile h sys info moment p hk d bp b
  have reg := (h.reference moment).toRegular
  have cap (m N) := physical_cap T f k bp y m N
    (Version.lift_scaled reg k B m N (W := W) (wm N))
  have reps : JointRepresentatives γ T f a (physical k B W) (B^k) :=
    representatives_of_tests reg (r.tests reg cap strictMono_id)
  exact ⟨W,y,wm,cap,reps,fun fields _ => joint_sequence h info moment p d bp b y cap fields reps⟩

end KacLandau.Hierarchy
end
