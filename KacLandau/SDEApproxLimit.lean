import KacLandau.SDEApproxWalk
import KacLandau.IntegratedWeak

/-!
# One-time laws of the random approximations

The estimates hold uniformly over all times and all meshes. The limit
uses the same fixed subnet at every time. It solves the forward equation
of the Cartesian SDE. The convergence here concerns one-time laws.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.SDE.Approx

abbrev Sample (n : ℕ) := Config n × Wiener.Path

def space (n : ℕ) (P : PDF Velocity) := (P.tensor n).prob.prod Wiener.law

variable {n : ℕ} (P : PDF Velocity) (γ : ℝ)

instance : IsProbabilityMeasure (space n P) := by unfold space; infer_instance

def process (γ : ℝ) (m : ℕ) (t : ℝ) (r : Sample n) :=
  state γ m r.1 ((schedule n).count m t) r.2

theorem process_meas (m : ℕ) (t : ℝ) :
    Measurable (process (n := n) γ m t) := state_meas _ _ _

theorem source_law (n : ℕ) :
    HasLaw Prod.fst (law n P.prob) (space n P) ∧
    IndepFun Prod.fst (path ∘ Prod.snd) (space n P) ∧
    IsBrownianReal (fun t r => Wiener.version t r.2) (space n P) := by
  have a : MeasurePreserving Prod.snd (space n P) Wiener.law := measurePreserving_snd
  rw [← PDF.prob_tensor]
  exact ⟨measurePreserving_fst.hasLaw,indepFun_prod measurable_id path_meas,
    ⟨⟨fun I => (Wiener.brownian.hasLaw I).comp a.hasLaw⟩,
    a.quasiMeasurePreserving.tendsto_ae.eventually Wiener.brownian.cont⟩⟩

theorem process_invariants (m : ℕ) (t : ℝ) (r : Sample n) :
    momentum (process γ m t r) = momentum r.1 ∧ energy (process γ m t r) = energy r.1 :=
  walk_invariants _ _ _ _ _

theorem process_expect (m : ℕ) (t : ℝ) (w : Test (Config n)) :
    (∫ r, w (process γ m t r) ∂space n P) =
      pair (P.tensor n).val ((collisions γ n).atTime m t w) := by
  change (∫ r, (w.comp (process_meas γ m t)) r ∂(P.tensor n).prob.prod Wiener.law) = _
  rw [integral_prod _ ((w.comp (process_meas γ m t)).integrable _)]
  refine Eq.trans ?_ ((P.tensor n).expect ((collisions γ n).atTime m t w).val)
  exact integral_congr_ae (ae_of_all _ fun x => state_expect γ m x _ w)

variable {P γ} {M T : ℝ}

theorem process_law (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (m : ℕ) (t : ℝ) :
    MeasurePreserving (process γ m t) (space n P)
      (a.evolve (collision_reversible γ n) m t).prob := by
  refine mp_of_test (process_meas γ m t) fun w => ?_
  rw [process_expect,← a.dual (collision_reversible γ n)]
  exact ((a.evolve (collision_reversible γ n) m t).expect w.val).symm

theorem process_limit (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : 0 < M) (h : ∀ᵐ v, P v ≤ M) (n : ℕ) :
    ∃ F : ℝ → PDF (Config n), IntegratedWeak (landauMaster γ n) T (P.tensor n) F ∧
      ∀ t, (∀ x, F t x ≤ M^n) ∧ Exchangeable (F t).prob ∧
        (∀ w : Test (Config n),
          Tendsto (fun m => ∫ r, w (process γ m t r) ∂space n P) subnet
            (𝓝 (∫ x, w x ∂(F t).prob))) ∧
        (∀ g : Config n → ℝ, Measurable g → Integrable g →
          Tendsto (fun m => ∫ r, g (process γ m t r) ∂space n P) subnet
            (𝓝 (∫ x, g x ∂(F t).prob))) := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (pow_pos b _) (pdf_tensor_cap h n)
  have e := collision_reversible γ n
  choose F l using a.exists_limit e (shells n)
    (fun m j => collision_conservative γ n _ (shell_radial n j) m)
  have c := master_consistent lo hi n
  have i : Exchangeable (P.tensor n).prob := by
    rw [PDF.prob_tensor]
    exact fun σ => mp_block P.prob σ.injective
  refine ⟨F,(integrated_iff p (fun φ d k => (c φ d k).int')).mpr (c.weak l),fun t =>
    ⟨(l t).cap,(collision_equivariant γ n).limit i (l t).dual,?_,?_⟩⟩
  · intro w
    simp_rw [process_expect,← (l t).dual w]
    exact Scheme.limit _ (P.tensor n).int w t
  · intro g mg ig
    rw [(l t).forward ig]
    refine (a.forward _ e t ig).congr fun m => ?_
    rw [int_mp (process_law a γ m t) mg,PDF.expect]

end KacLandau.SDE.Approx
end
