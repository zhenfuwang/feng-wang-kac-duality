import KacLandau.WeakEquation
import KacLandau.System

/-! # Recovering the symmetries of the limiting particle law -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def reindex (σ : Perm n) (x : Config n) : Config n := x ∘ σ

@[fun_prop] theorem reindex_meas (σ : Perm n) : Measurable (reindex σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

theorem pdf_tensor_cap {f : PDF Velocity} {M : ℝ} (c : ∀ᵐ x, f x ≤ M) (n : ℕ) :
    ∀ᵐ x, f.tensor n x ≤ M^n := by
  have e (i : Fin n) : ∀ᵐ x : Config n, f (x i) ≤ M := by
    rw [volume_pi]
    exact (MeasureTheory.Measure.quasiMeasurePreserving_eval (α := fun _ : Fin n => Velocity) (fun _ => volume) i).ae c
  filter_upwards [ae_all_iff.mpr e] with x hx
  rw [PDF.tensor_apply]
  simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i => f (x i)) (g := fun _ => M)
    (fun i _ => f.nonneg _) (fun i _ => hx i)

namespace Scheme
variable {S : Scheme (Config n)} {L : Generator (Config n)} {T : ℝ} {P : PDF (Config n)}
  {F : ℝ → PDF (Config n)} {C : ℝ}

def Equivariant (S : Scheme (Config n)) : Prop :=
  ∀ (σ : Perm n) m (w : Test (Config n)),
    S.move m (w.comp (reindex_meas σ)) = (S.move m w).comp (reindex_meas σ)

def Conservative (S : Scheme (Config n)) : Prop :=
  ∀ (w : Test (Config n)), Radial w → ∀ m, S.move m w = w

theorem Equivariant.walk (h : S.Equivariant) (σ : Perm n) (m k : ℕ) (w : Test (Config n)) :
    S.atStep m k (w.comp (reindex_meas σ)) = (S.atStep m k w).comp (reindex_meas σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [atStep,Function.iterate_succ_apply'] at *
    rw [ih,h]

theorem Equivariant.limit (h : S.Equivariant) (hp : Exchangeable P.prob)
    {t : ℝ} {Q : PDF (Config n)}
    (e : ∀ w : Test (Config n), S.value P.val w t = ∫ x, w x ∂Q.prob) :
    Exchangeable Q.prob := by
  intro σ
  apply mp_of_test (reindex_meas σ)
  intro w
  change (∫ x, w.comp (reindex_meas σ) x ∂Q.prob) = _
  rw [← e,← e]
  apply tendsto_nhds_unique (S.limit P.int _ _)
  refine (S.limit P.int w t).congr fun m => ?_
  rw [atTime,atTime,h.walk]
  have a := int_mp (hp σ) (S.atStep m (S.count m t) w).meas
  rw [P.expect,P.expect] at a
  exact a.symm

/-- The three structural properties needed downstream, and the forward-backward pairing. -/
structure ParticleLimit (S : Scheme (Config n)) (P Q : PDF (Config n)) (C t : ℝ) : Prop where
  cap : ∀ᵐ x, Q x ≤ C
  symm : Exchangeable Q.prob
  norm : NormalSystem Q
  dual : ∀ w : Test (Config n), S.value P.val w t = ∫ x, w x ∂Q.prob

theorem particle_limit (c : S.Consistent L) (h : S.Reversible) (d : S.Conservative)
    (eq : S.Equivariant) {f : PDF Velocity} (q : UniqueWeak L T (f.tensor n) F)
    (e : NormalEnergy f) {M : ℝ} (hm : 1 ≤ M) (b : ∀ᵐ x, f x ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ParticleLimit S (f.tensor n) (F t) (M^n) t := by
  obtain ⟨a⟩ := Start.exists_of_cap (pow_pos (zero_lt_one.trans_le hm) _) (pdf_tensor_cap b n)
  obtain ⟨k,u,v⟩ := c.identify a h (shells n) (fun m i => d _ (shell_radial n i) m) q ht
  have p : Exchangeable (f.tensor n).prob := by
    rw [PDF.prob_tensor]
    exact fun σ => mp_block f.prob σ.injective
  have y := eq.limit p u
  have z := conserve (fun w hw => v w (d w hw)) (e.tensor n)
  exact ⟨k,y,normal_of_exchangeable y z.1 z.2,u⟩

end Scheme
end KacLandau
end
