import KacLandau.HierarchyPatchExtraction

/-! # Connecting the local limit to uniqueness

For the energy argument it suffices to extend the tested equations
to an integrated energy balance with continuity against the single
frozen terminal slice. This does not assume terminal data or joint
measurability of the chosen energy representative.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality
variable {T γ M B A : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {C v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

def EnergyRepresentative (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  ∃ (C : Levels) (G : Gradients), EnergyBalance γ T f a C G ∧
    (∀ n, ∀ᵐ t ∂times T, C n t =ᵐ[law n (f t).prob] v n t) ∧
    ∀ n, 0 < n → Measurable (C n T) ∧ (∃ D, ∀ x, ‖C n T x‖ ≤ D) ∧
      ContinuousWithinAt (testPair f C n (C n T)) (Icc 0 T) T

theorem energy_of_integrated (h : Regular f a) (p : 0 < T)
    (u : Trace.Integrated γ T f a C)
    (eq : ∀ n, ∀ᵐ t ∂times T, C n t =ᵐ[law n (f t).prob] v n t) :
    EnergyRepresentative γ T f a v := by
  have t := right_mem_Icc.mpr p.le
  exact ⟨C,_,u.balance h p,eq,fun n _ => ⟨(u.slices n _ t).1,(u.slices n _ t).2,u.weak n _ t _ t⟩⟩

theorem LocalLimit.frozen (e : LocalLimit γ T f a v n) (p : 0 < T)
    (eq : ∀ᵐ t ∂times T, C n t =ᵐ[law n (f t).prob] v n t)
    (m : Measurable (C n T)) (d : ∃ D, ∀ x, ‖C n T x‖ ≤ D)
    (c : ContinuousWithinAt (testPair f C n (C n T)) (Icc 0 T) T)
    (i : MemLp (C n T) 2 (law n (f T).prob)) :
    C n T =ᵐ[law n (f T).prob] 0 := by
  obtain ⟨D,r⟩ := d
  have v' := e.moving _ m D r
  have y : Tendsto (testPair f C n (C n T)) (terminalFilter T) (𝓝 0) := by
    refine v'.congr' ?_
    filter_upwards [eq.filter_mono (terminalFilter_le p)] with t ht
    exact integral_congr_ae (ht.symm.mul (EventuallyEq.refl _ (C n T)))
  have j : terminalFilter T ≤ 𝓝[Icc 0 T] T :=
    le_trans inf_le_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (near_terminal p)))
  have k := tendsto_nhds_unique (c.tendsto.mono_left j) y
  simp only [testPair,← sq] at k
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i.integrable_sq).mp k
  exact z.mono fun _ hx => sq_eq_zero_iff.mp hx

theorem EnergyRepresentative.vanish (e : EnergyRepresentative γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (p : 0 < T)
    (b : ∀ n, Cap (times T) volume (lift f (v n)) A)
    (l : ∀ n, 0 < n → LocalLimit γ T f a v n) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  obtain ⟨C,G,u,eq,j⟩ := e
  have bound : ∃ D : ℝ, ∀ n, ∀ᵐ t ∂times T, levelEnergy f C n t ≤ D := by
    refine ⟨A^2,fun n => ?_⟩
    filter_upwards [(b n).bound,eq n] with t ht et
    rw [lift_mass] at ht
    exact (integral_congr_ae (et.pow_const 2)).trans_le ht
  have zero := positive_levels h info moment p u bound
    (fun n hn => (l _ hn).frozen p (eq _) (j n hn).1 (j n hn).2.1 (j n hn).2.2
      (u.spatial _ _ (right_mem_Icc.mpr p.le)))
  intro n hn
  filter_upwards [ae_restrict_mem measurableSet_Icc,eq n] with t ht et
  exact et.symm.trans (zero t ht n hn)

theorem patch_sequence (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (p : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (split : PatchIdentity γ f a W k B)
    (energy : ∀ v, Rows.Spatial f T v → (∀ m, Rows.Joint (v m)) →
      (∀ m, Cap (times T) volume (lift f (v m)) A) →
      (∀ m, 0 < m → LocalLimit γ T f a v m) → EnergyRepresentative γ T f a v)
    (hn : 0 < n) (g : ℝ → Config n → ℝ) (i : MixedTest (times T) volume (lift f g)) :
    Tendsto (fun N => ∫ t, Compactness.timePair f (Compactness.scaled f (physical k B W) n N) g t ∂times T)
      atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨s,hs,j⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,y⟩ := extraction_of_frequently_atTop j
  obtain ⟨θ,v,q,sp,r,vc,d⟩ := joint_extraction (h.reference moment).toRegular
    (fun m j => Compactness.scaled f (physical k B W) m (ψ j)) (fun m j => cap m (ψ j))
  have w : TestsLimit f T (physical k B W) (ψ ∘ θ) v := d
  have l := split.local_limit h info moment p c bp bd dual (e.comp q) w (fun m => ⟨_,vc m⟩) cap
  have zero := (energy _ sp r vc l).vanish h info moment p vc l n hn
  have a0 : (∫ t, Compactness.timePair f (v n) g t ∂times T) = 0 := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := times T)]
    refine integral_congr_ae ?_
    filter_upwards [zero] with t et
    unfold Compactness.timePair
    rw [← integral_zero (Config n) ℝ (μ := law n (f t).prob)]
    refine integral_congr_ae ?_
    filter_upwards [et] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have a' := d n g i
  rw [a0] at a'
  obtain ⟨l,hl⟩ := (a'.eventually_mem hs).exists
  exact y (θ l) hl

end KacLandau.Hierarchy.Bridge
end
