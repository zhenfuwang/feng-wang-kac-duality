import KacLandau.Article
import KacLandau.AppendixNextDissipation
import KacLandau.SDEMeshArticle

/-! # The bounded master equation and the actual particle laws

These versions discharge particle uniqueness using the weak equation.
For any prescribed bounded integrated solution we also identify its
one-time laws on the entire closed interval with those of the SDE.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace KacLandau
open SDE SDE.Driver SDE.Approx

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}
    {P : PDF (Config n)} {G : ℝ → PDF (Config n)} {F : Ensemble}

theorem CbWeak.unique_master (u : CbWeak γ T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (tp : 0 < T) : UniqueCb γ T P G := by
  have c (w : ℝ → PDF (Config n)) (h : CbWeak γ T P w) :=
    (integrated_iff (P := P) tp (fun φ d k =>
      (master_consistent lo hi n φ d k).int')).mpr (h.compact tp)
  exact ⟨u,fun w h => (ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
    (c w h).same_density (c G u) lo hi tp ht⟩

namespace Article

theorem uniform_of_weak (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sys : ∀ n, 0 < n → IntegratedWeak (landauMaster γ n) T ((f 0).tensor n) (F n)) :
    UniformChaos T F f :=
  uniform h (fun n hn => (sys n hn).unique_master h.lower h.upper tp) info mom tp

theorem uniform_of_cb (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sys : ∀ n, 0 < n → CbWeak γ T ((f 0).tensor n) (F n)) :
    UniformChaos T F f :=
  bounded_tests h info mom tp fun n hn => (sys n hn).unique_master h.lower h.upper tp

def Realization (γ T M : ℝ) (P : PDF Velocity) (G : ℝ → PDF (Config n)) :=
  ∃ (Q : ProbabilityMeasure (Trajectory n))
    (V : ℝ → Source n (Trajectory n) → Config n)
    (Y : Channel n → ℝ≥0 → Source n (Trajectory n) → ℝ)
    (Z : Fin n → Fin n → ℝ≥0 → Source n (Trajectory n) → Velocity)
    (ℱ : Filtration (Ω := Source n (Trajectory n)) ℝ≥0 inferInstance),
      ParticleSystem γ T M P G V Y Z ℱ (source n (Q : Measure (Trajectory n)))

theorem sde_family (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) :
    ∃ F : Ensemble, (∀ n, Realization γ T M (f 0) (F n)) ∧
      IntegratedFamily γ T (f 0) F ∧ UniformChaos T F f ∧
      (∀ n, AntitoneOn (fun t => (F n t).entropy) (Icc 0 T)) ∧
      ∀ n (G : ℝ → PDF (Config n)),
        IntegratedWeak (landauMaster γ n) T ((f 0).tensor n) G →
        ∀ t ∈ Icc 0 T, ∀ᵐ x, G t x = F n t x := by
  choose Q F V Y Z ℱ e using sde_exists h.lower h.upper tp
    (lt_of_lt_of_le zero_lt_one h.one) h.initial_cap
  refine ⟨F,fun n => ⟨Q n,V n,Y n,Z n,ℱ n,e n⟩,
    fun n _ => (e n).master.unique_master h.lower h.upper tp,
    uniform_of_weak h info mom tp (fun n _ => (e n).master),fun n => ?_,
    fun n _ u _ ht => u.same_density (e n).master h.lower h.upper tp ht⟩
  exact (e n).master.entropy_antitone h.lower h.upper tp
    (Appendix.product_energy (h.normal 0 le_rfl).int n).1

end Article
end KacLandau
end
