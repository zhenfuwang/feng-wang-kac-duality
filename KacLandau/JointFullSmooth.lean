import KacLandau.JointFullExchange

/-!
# Joint Fisher monotonicity for exchangeable classical master trajectories

The pair estimate uses no cutoff slope assumption. It applies directly to
the unregularized equation for each exponent from Coulomb to hard spheres.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
open JointFisher.Angular

variable {n : ℕ} {P Q : PDF (Config n)} {γ T s t : ℝ} {F : ℝ → PDF (Config n)}

theorem JointFisher.Angular.ClassicalMaster.antitone_exchangeable (a : ClassicalMaster γ T F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (e : ∀ r ∈ Icc 0 T, Exchangeable (F r).prob) :
    AntitoneOn (fun r => (F r).jointFisher) (Icc 0 T) := by
  intro u hu v hv h
  change (F v).jointFisher ≤ (F u).jointFisher
  rw [a.spatial hu,a.spatial hv]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_nonpos,a.change hu hv h]
  apply integral_nonpos_of_ae
  refine ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hu.1 hv.2) le_rfl) ?_
  filter_upwards [a.spaceTime.prod_right_ae,a.fluxes,ae_restrict_mem measurableSet_Ioc]
    with r b k y
  have l : r ∈ Icc 0 T := ⟨y.1.le,y.2⟩
  exact Full.derivative_le lo hi (a.smooth r l) (a.positive r l)
    (Full.pair_even (a.smooth r l).continuous (e r l)) k b

theorem IntegratedWeak.jointFisher_of_classical (q : IntegratedWeak (landauMaster γ n) T P F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (e : Exchangeable P.prob) (a : ClassicalMaster γ T F) :
    AntitoneOn (fun r => (F r).jointFisher) (Icc 0 T) :=
  a.antitone_exchangeable lo hi fun _ => Full.exchange q lo hi e

theorem JointFisher.Angular.limit_le_exchangeable {G : ℕ → ℝ → PDF (Config n)}
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (a : ∀ k, ClassicalMaster γ T (G k))
    (e : ∀ k r, r ∈ Icc 0 T → Exchangeable (G k r).prob)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (u : s ≤ t)
    (h : ∀ g : Config n → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun k => ∫ x, g x ∂(G k t).prob) atTop (𝓝 (∫ x, g x ∂Q.prob)))
    (b : ∀ C, P.jointFisher < C → ∀ᶠ k in atTop, (G k s).jointFisher ≤ C) :
    Q.jointFisher ≤ P.jointFisher := by
  refine le_of_forall_gt_imp_ge_of_dense (fun C d =>
    PDF.jointFisher_le_of_tendsto (G := fun k => G k t) h ?_)
  filter_upwards [b C d] with k hk
  exact ((a k).antitone_exchangeable lo hi (e k) hs ht u).trans hk

end KacLandau
end
