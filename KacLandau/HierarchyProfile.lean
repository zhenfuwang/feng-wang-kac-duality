import KacLandau.HierarchyAllLevels

/-! # The variational representative determined by the terminal statistic

The mean at level zero is retained explicitly. For this representative
the trace is strong in space and all the time and space derivatives
vanish. The next step is to identify limits with this representative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace KacLandau.Hierarchy

def traceProfile (c : ℝ) : Levels := fun n _ _ => if n = 0 then c else 0

variable {γ T : ℝ} {f : Curve} {a : ScalarField}

theorem trace_smooth (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × Config n => traceProfile c n z.1 z.2) := contDiff_const

theorem trace_gradient (c : ℝ) (n : ℕ) (t : ℝ) :
    spatialGradient (traceProfile c n t) = 0 := by
  funext i x j
  unfold traceProfile
  simp [spatialGradient,dir]

theorem trace_energy (f : Curve) (c : ℝ) (n : ℕ) :
    levelEnergy f (traceProfile c) n = fun _ => (if n = 0 then c else 0)^2 := by
  funext t
  simp [levelEnergy,normSq,traceProfile]

theorem trace_rate (γ : ℝ) (f : Curve) (a : ScalarField) (c : ℝ) (n : ℕ) :
    energyRate γ f a (traceProfile c) (levelGradients (traceProfile c)) n = 0 := by
  funext t
  cases n <;>
    simp [energyRate,production,levelGradients,trace_gradient,gradientTerm,gradientDensity,
      slotGradient,form,contract,outer,sameLevel,higherLevel,traceProfile]

theorem trace_weakRate (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ) (c : ℝ)
    (n : ℕ) (t : ℝ) (ψ : Config n → ℝ) :
    weakRate γ P b (traceProfile c n t) (traceProfile c (n+2) t) ψ = 0 := by
  cases n <;>
    simp [weakRate,gradientPair,trace_gradient,slotGradient,transportPair,weightVariation,
      tensorDot,form,dot,contract,outer,samePair,higherLevel,traceProfile]

theorem trace_variational (γ T : ℝ) (f : Curve) (a : ScalarField) (c : ℝ) :
    VariationalSolution γ T f a (traceProfile c) := by
  refine ⟨fun _ _ _ => memLp_const _,?_,?_,?_,?_,?_,?_⟩
  · intro n t _
    exact ⟨contDiff_const,fun _ _ => rfl,⟨‖if n = 0 then c else 0‖,fun _ => le_rfl⟩,
      ⟨0,fun i x j => by simp [trace_gradient]⟩⟩
  · intro n
    refine ae_of_all _ fun t => ?_
    rw [trace_gradient]
    cases n with
    | zero => exact True.intro
    | succ n =>
      intro i
      have e : gradientDensity γ (slotGradient (0 : Fin (n+1) → Config (n+1) → Vec) i) = 0 := by
        funext z
        simp [gradientDensity,slotGradient,form,outer,contract]
      rw [e]
      exact integrable_zero _ _ _
  · intro n
    rw [trace_energy]
    exact continuousOn_const
  · intro n _ _
    rw [trace_energy]
    exact differentiableAt_const _
  · intro n
    rw [trace_rate]
    exact integrableOn_zero
  intro n ψ _ t _
  rw [trace_weakRate]
  cases n with
  | zero =>
    have e : testPair f (traceProfile c) 0 ψ = fun _ => c * ψ 0 := by
      funext t
      unfold testPair
      have v (x : Config 0) : ψ x = ψ 0 := congrArg ψ (Subsingleton.elim _ _)
      simp [traceProfile,v]
    rw [e]
    exact hasDerivAt_const _ _
  | succ n =>
    unfold testPair
    simp only [traceProfile,Nat.succ_ne_zero,↓reduceIte,zero_mul,integral_zero]
    exact hasDerivAt_const _ _

theorem strong_trace (T : ℝ) (f : Curve) {φ : Velocity → ℝ} {B : ℝ} (k : ℕ)
    (i : Integrable φ (f T).prob) (b : ∀ x, |φ x| ≤ B) (n : ℕ) :
    Tendsto (fun N => ∫ x, (terminalScaled (f T).prob k φ n N x -
      traceProfile ((∫ v, φ v ∂(f T).prob)^k) n T x)^2 ∂law n (f T).prob) atTop (𝓝 0) :=
  terminal_l2 i b k n

end KacLandau.Hierarchy
end
