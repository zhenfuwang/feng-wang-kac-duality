import KacLandau.IntegratedSystem

/-!
# Existence for the finite particle Cauchy problem

The reversible, conservative collision approximation already supplies a weak
solution. Uniqueness is needed to identify it with an arbitrarily prescribed
solution. No uniqueness is used in the construction.
-/

noncomputable section
open MeasureTheory Filter Set
namespace KacLandau

variable {γ T M : ℝ} {P : PDF Velocity} {F : Ensemble}

/-- Identification of a full family by testing against the approximating walk. -/
def Selected (γ T M : ℝ) (P : PDF Velocity) (F : Ensemble) :=
  ∀ n : ℕ, ∀ t ∈ Icc 0 T,
    Scheme.ParticleLimit (collisions γ n) (P.tensor n) (F n t) (M^n) t

theorem MasterFamily.selected (q : MasterFamily γ T P F)
    (a : -3 ≤ γ) (b : γ ≤ 1) (e : NormalEnergy P) (m : 1 ≤ M) (c : ∀ᵐ v, P v ≤ M) :
    Selected γ T M P F :=
  fun n _ ht => master_limit a b (q.all n) e m c ht

theorem exists_particle_law (a : -3 ≤ γ) (b : γ ≤ 1)
    (e : NormalEnergy P) (m : 1 ≤ M) (c : ∀ᵐ v, P v ≤ M) (n : ℕ) :
    ∃ G : ℝ → PDF (Config n), BoundedWeak (landauMaster γ n) T (P.tensor n) G ∧
      ∀ t, Scheme.ParticleLimit (collisions γ n) (P.tensor n) (G t) (M^n) t := by
  have h := collision_reversible γ n
  have d := collision_conservative γ n
  obtain ⟨q⟩ := Scheme.Start.exists_of_cap (pow_pos (zero_lt_one.trans_le m) _) (pdf_tensor_cap c n)
  choose G l using q.exists_limit h (shells n) (fun r i => d _ (shell_radial n i) r)
  refine ⟨G,(master_consistent a b n).weak l,fun t => ?_⟩
  have u := (l t).dual
  have p : Exchangeable (P.tensor n).prob := by
    rw [PDF.prob_tensor]
    exact fun σ => mp_block P.prob σ.injective
  have y := (collision_equivariant γ n).limit p u
  have z := conserve (P := G t) (fun w hw => (l t).inv w (d w hw)) (e.tensor n)
  exact ⟨ae_of_all _ (l t).cap,y,normal_of_exchangeable y z.1 z.2,u⟩

theorem exists_selected (a : -3 ≤ γ) (b : γ ≤ 1) (hT : 0 < T)
    (e : NormalEnergy P) (m : 1 ≤ M) (c : ∀ᵐ v, P v ≤ M) :
    ∃ G : Ensemble, (∀ n, IntegratedWeak (landauMaster γ n) T (P.tensor n) (G n)) ∧
      Selected γ T M P G := by
  choose G j k using exists_particle_law (T := T) a b e m c
  exact ⟨G,fun n => (integrated_iff hT
    (fun φ v w => (master_consistent a b n φ v w).int')).mpr (j n),fun n t _ => k n t⟩

end KacLandau
end
