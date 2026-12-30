import KacLandau.ParabolicVariation

/-!
# Strong vanishing-viscosity limit on every finite time interval

The positive-viscosity laws and the unique master solution start at one
fixed bounded density, with arbitrary correlations. Both L¹ and L² errors
go to zero uniformly in time, including the initial time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier Parabolic

variable {n : ℕ} {P : PDF (Config n)} {γ M : ℝ}

theorem strong_viscosity_limit (lo : -3 ≤ γ) (hi : γ ≤ 1) (m : 0 < M)
    (b : ∀ᵐ x, P x ≤ M) :
    ∃ (F : ℝ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      (∀ (ε : ℝ) (e : 0 < ε), (∀ t x, F ε t x ≤ M) ∧
        (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T P (F ε)) ∧
        (∃ V, Strong M (F ε) V ∧ Trace P V ∧ Powers (regularized γ ε cutoffProfile n) V) ∧
        ∀ t w, (ViscousWalk.walk γ e profile_truncation n).value P.val w t =
          ∫ x, w x ∂(F ε t).prob) ∧
      (∀ t x, G t x ≤ M) ∧ (∃ V, Strong M G V ∧ Trace P V) ∧
      ∀ T > 0, UniqueIntegrated (landauMaster γ n) T P G ∧
        TendstoUniformlyOn (fun ε t => ∫ x, (F ε t x - G t x)^2)
          (fun _ => 0) (𝓝[>] 0) (Icc 0 T) ∧
        TendstoUniformlyOn (fun ε t => ∫ x, |F ε t x - G t x|)
          (fun _ => 0) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap m b
  have regular (ε : ℝ) : ∃ U : ℝ → PDF (Config n), ∀ e : 0 < ε,
      (∀ t x, U t x ≤ M) ∧ (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T P U) ∧
      (∃ V, Strong M U V ∧ Trace P V ∧ Powers (regularized γ ε cutoffProfile n) V) ∧
      (∀ t w, (ViscousWalk.walk γ e profile_truncation n).value P.val w t =
        ∫ x, w x ∂(U t).prob) ∧
      ∀ t ≥ 0, overlap (U t) (U t) ≤ overlap (U (2*t)) P := by
    by_cases p : 0 < ε
    · have d := ViscousWalk.consistent γ p profile_truncation n lo hi
      choose U l using ViscousWalk.exists_limit a
        (ViscousWalk.reversible γ p profile_truncation n) d
      obtain ⟨V,u⟩ := strong d.dense l
      exact ⟨U,fun _ => ⟨fun t => (l t).cap,
        fun _ q => (integrated_iff q (fun φ v k => (d φ v k).int')).mpr (d.weak l),
        ⟨V,u,trace d.dense l u,u.powers (regularized_core γ p profile_smooth profile_zero n)
          (fun _ => d.weak l)⟩,fun s => (l s).dual,fun _ r => double_bound d.dense l r⟩⟩
    exact ⟨fun _ => P,fun q => (p q).elim⟩
  choose F f using regular
  have r := collision_reversible γ n
  have d := collision_conservative γ n
  choose G l using a.exists_limit r (shells n) (fun j i => d _ (shell_radial n i) j)
  have k := master_consistent lo hi n
  obtain ⟨V,u⟩ := strong k.dense l
  have g (T : ℝ) (q : 0 < T) : IntegratedWeak (landauMaster γ n) T P G :=
    (integrated_iff q (fun φ v z => (k φ v z).int')).mpr (k.weak l)
  refine ⟨F,G,fun ε e => ⟨(f ε e).1,(f ε e).2.1,(f ε e).2.2.1,(f ε e).2.2.2.1⟩,fun t => (l t).cap,
    ⟨V,u,trace k.dense l u⟩,fun T q => ?_⟩
  have i (t) (_ : 0 ≤ t) := ((G t).in_l2 (ae_of_all _ (l t).cap)).1
  have j (ε) (e : ε ∈ Ioc (0:ℝ) 1) (t) (_ : 0 ≤ t) :=
    ((F ε t).in_l2 (ae_of_all _ ((f ε e.1).1 t))).1
  have c (R : PDF (Config n)) : ContinuousOn (fun t => overlap (G t) R) (Ici 0) := by
    refine ((k.dense.cont R.int a.test).const_mul M).congr fun t _ => ?_
    dsimp only
    rw [← (l t).forward R.int,(G t).expect]
    rfl
  have w (R : PDF (Config n)) :
      TendstoUniformlyOn (fun ε t => overlap (F ε t) R) (fun t => overlap (G t) R)
        (𝓝[>] 0) (Icc 0 (2*T)) := by
    have h : WeakTests (fun _ : ℝ => P) (𝓝[>] 0) P := fun _ _ _ => tendsto_const_nhds
    have p : 0 < 2*T := by positivity
    simpa only [PDF.expect,overlap] using continuum_converges (F := F)
      (fun ε e => (f ε e.1).2.1 _ p) profile_truncation lo hi h m b
      (fun ε e t _ => ae_of_all _ ((f ε e.1).1 t)) p (g _ p) (Or.inl R.int)
  have z := uniform_delta i j (fun _ s => master_square lo hi l s)
    (fun ε e => (f ε e.1).2.2.2.2) c w
  exact ⟨(g T q).unique_master lo hi q,z,uniform_distance (g T q) i j z⟩

end KacLandau.Appendix
end
