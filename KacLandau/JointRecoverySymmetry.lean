import KacLandau.JointRecoveryInformation

/-! # Exchangeability of the joint recovery sequence -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open Entropy.Root
open Appendix.Restart (gaussianLaw gauss_cap gauss_pos gauss_smooth)
variable {C : ℝ} {R : PDF (Config n)}


theorem energy_permute (σ : Perm n) (x : Config n) :
    energy (x ∘ σ) = energy x := Equiv.sum_comp σ (fun i => kinetic (x i))

theorem perm_embedding (σ : Perm n) :
    MeasurableEmbedding (fun x : Config n => x ∘ σ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Velocity) σ).symm.measurableEmbedding

theorem spread_formula (R : PDF (Config n)) (m : ℕ) (x : Config n) :
    spread m R x = ∫ y, Barrier.cutoff m y ^ 2 * kernel m (x-y) ∂R.prob := by
  rw [spread,mollify,convolution_mul,PDF.expect]
  exact integral_congr_ae (ae_of_all _ fun y => by unfold core; ring)

theorem spread_permute (e : Exchangeable R.prob) (m : ℕ) (σ : Perm n) (x : Config n) :
    spread m R (x ∘ σ) = spread m R x := by
  rw [spread_formula,spread_formula]
  refine Eq.trans ((e σ).integral_comp (perm_embedding σ)
    (fun y => Barrier.cutoff m y ^ 2 * kernel m (x ∘ σ - y))).symm ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have a : x ∘ σ - y ∘ σ = (x-y) ∘ σ := rfl
  have b : radius m • (y ∘ σ) = (radius m • y) ∘ σ := rfl
  simp only [a,Barrier.cutoff,shellCut,b,kernel,Entropy.Root.raw,energy_permute]

theorem law_permute (e : Exchangeable R.prob) (m : ℕ) (σ : Perm n) (x : Config n) :
    approxLaw R m (x ∘ σ) = approxLaw R m x := by
  have q : gaussianLaw n (x ∘ σ) = gaussianLaw n x :=
    Equiv.prod_comp σ (fun i => Equilibrium.law (x i))
  simp only [approxLaw,spread_permute e,q]

theorem law_exchange (e : Exchangeable R.prob) (m : ℕ) :
    Exchangeable (approxLaw R m).prob := by
  intro σ
  have h : MeasurePreserving (fun x : Config n => x ∘ σ) volume volume := by
    rw [volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Velocity)) σ).symm
  apply mp_of_test h.measurable
  intro u
  rw [PDF.expect,PDF.expect]
  refine Eq.trans ?_ (h.integral_comp (perm_embedding σ) (fun x => approxLaw R m x * u x))
  simp only [law_permute e]

end KacLandau.JointFisher.Recovery
end
