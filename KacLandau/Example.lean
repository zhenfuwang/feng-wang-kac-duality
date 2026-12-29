import KacLandau.PolynomialUnique
import KacLandau.Stationary

/-! # A direct application of the full theorem and a uniqueness-free special case -/

noncomputable section
open MeasureTheory Set
namespace KacLandau

namespace MaxwellMolecules

variable {T M : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {F : Ensemble}

theorem cb_unique {n : ℕ} {Q : PDF (Config n)} {G : ℝ → PDF (Config n)}
    (h : CbWeak 0 T Q G) (p : 0 < T) : UniqueCb 0 T Q G := by
  refine ⟨h,fun H g => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact PDF.same (same (g.compact p) (h.compact p) t ht)

theorem integrated_unique {n : ℕ} {Q : PDF (Config n)} {G : ℝ → PDF (Config n)}
    (h : IntegratedWeak (landauMaster 0 n) T Q G) (p : 0 < T) :
    UniqueIntegrated (landauMaster 0 n) T Q G := by
  have d := master_consistent (γ := 0) (by norm_num) (by norm_num) n
  exact (unique_integrated_iff p (fun φ b k => (d φ b k).int')).mpr
    (unique ((integrated_iff p (fun φ b k => (d φ b k).int')).mp h))

/-- No uniqueness hypothesis on either equation is needed for Maxwell molecules. -/
theorem uniform (h : SmoothSolution 0 M f a)
    (sys : ∀ n : ℕ, 0 < n → IntegratedWeak (landauMaster 0 n) T ((f 0).tensor n) (F n))
    (info : FiniteFisher 0 (f 0)) (moment : HighMoment 0 (f 0)) (p : 0 < T) :
    UniformChaos T F f :=
  Article.uniform h (fun n hn => integrated_unique (sys n hn) p) info moment p

/-- Well-posedness in the bounded integrated class for factorized data. -/
theorem well_posed (p : 0 < T) (e : NormalEnergy P) (m : 1 ≤ M)
    (c : ∀ᵐ x, P x ≤ M) (n : ℕ) :
    ∃ G, UniqueIntegrated (landauMaster 0 n) T (P.tensor n) G := by
  obtain ⟨H,d,_⟩ := exists_selected (γ := 0) (by norm_num) (by norm_num) p e m c
  exact ⟨H n,integrated_unique (d n) p⟩

end MaxwellMolecules

namespace Equilibrium

/-- An instance of the particle hypothesis for each finite horizon. -/
theorem unique_family {T : ℝ} (p : 0 < T) :
    CbFamily 0 T law (fun n _ => law.tensor n) :=
  fun n _ => MaxwellMolecules.cb_unique (particle (by norm_num) (by norm_num) T n) p

/-- Apply the main theorem without assuming any PDE, trace, moment, or uniqueness fact. -/
theorem example_all {T : ℝ} (p : 0 < T) :
    UniformChaos T (fun n _ => law.tensor n) (fun _ => law) := by
  let h := solution (γ := 0) (by norm_num) (by norm_num)
  obtain ⟨u,j⟩ := fisher 0
  obtain ⟨m,v,w⟩ := high 0
  exact paper (γ := 0) ⟨h.lower,h.upper⟩ p (fun _ => law) (fun n _ => law.tensor n)
    ⟨_,h.initial_cap⟩ ⟨_,h.bounded⟩ h.normal h.trace path.S path.D path.value path.diff
    path.cont (fun t ht x => by rw [show path.D t x = 0 from rfl]; exact h.equation t ht x)
    (unique_family p) u j.meas j.weak j.finite m v w

end Equilibrium
end KacLandau
end
