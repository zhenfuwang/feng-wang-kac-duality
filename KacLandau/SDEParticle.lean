import KacLandau.SDELocalization
import KacLandau.PolynomialOrbit

/-!
# The individual stochastic equations of §1.2

For each velocity coordinate, the antisymmetric Itô sums converge in
probability to the change in velocity minus the time-integrated drift.
The same paths conserve momentum and energy and their one-time laws
satisfy the integrated master equation under the stated density bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal Topology
namespace KacLandau.SDE
open MaxwellMolecules

variable {n : ℕ} {Ω : Type*}

def upperIncrement (W : Channel n → ℝ≥0 → Ω → ℝ) (s t : ℝ) (ω : Ω) : Increments n :=
  fun i j a => if l : (i,j) ∈ edges n then increment W (⟨(i,j),l⟩,a) s t ω else 0

def particleKick (γ : ℝ) (x : Config n) (u : Increments n) (i : Fin n) (a : Axis) :=
  √(2 / (n : ℝ)) * ∑ j, ∑ r, sigma γ (x i - x j) a r * oriented u i j r

def particleSum (γ : ℝ) (V : ℝ → Ω → Config n) (W : Channel n → ℝ≥0 → Ω → ℝ)
    (i : Fin n) (a : Axis) (t : ℝ) (m : ℕ) (ω : Ω) :=
  ∑ k : Fin (m+1), particleKick γ (V (mesh m t k) ω)
    (upperIncrement W (mesh m t k) (mesh m t (k.val+1)) ω) i a

theorem particleKick_eq (γ : ℝ) (x : Config n) (u : Increments n) (i : Fin n) (a : Axis) :
    particleKick γ x u i a =
      ∑ e ∈ edges n, ∑ r, noise γ x e r i a * u e.1 e.2 r := by
  have h := congrArg (EuclideanSpace.proj a : Velocity →L[ℝ] ℝ) (noise_apply γ x u i)
  rw [Finset.sum_apply] at h
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply] at h
  unfold particleKick
  simp only [mul_comm (sigma _ _ _ _),mul_comm (noise _ _ _ _ _ _)]
  exact h.symm

theorem particleSum_eq (γ : ℝ) (V : ℝ → Ω → Config n) (W : Channel n → ℝ≥0 → Ω → ℝ)
    (i : Fin n) (a : Axis) (t : ℝ) :
    particleSum γ V W i a t = stochasticSum γ V W (coord (i,a)) t := by
  funext m ω
  rw [particleSum,stochasticSum,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [particleKick_eq,← Finset.sum_coe_sort,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun r _ => ?_
  rw [integrand,ContinuousLinearMap.fderiv,coord_apply,upperIncrement,dite_eq_left e.property]

theorem coordinate_generator (γ : ℝ) (x : Config n) (i : Fin n) (a : Axis) :
    generator γ n (coord (i,a)) x =
      (2 / (n:ℝ)) * ∑ j, drift γ (x i - x j) a := by
  have y : fderiv ℝ (coord (i,a)) = fun _ => coord (i,a) :=
    funext fun _ => ContinuousLinearMap.fderiv _
  simp [generator,y]
  have z := congrArg (EuclideanSpace.proj a : Velocity →L[ℝ] ℝ) (field_apply γ x i)
  rw [map_smul,map_sum,smul_eq_mul] at z
  exact z

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {γ T : ℝ} {V : ℝ → Ω → Config n} {W : Channel n → ℝ≥0 → Ω → ℝ}

theorem ItoExpansion.particle_equation (h : ItoExpansion γ T V W P) (i : Fin n) (a : Axis)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    TendstoInMeasure P (particleSum γ V W i a t) atTop
      (fun ω => V t ω i a - V 0 ω i a -
        ∫ s in Ioc 0 t, (2 / (n:ℝ)) * ∑ j, KacLandau.drift γ (V s ω i - V s ω j) a) := by
  rw [particleSum_eq]
  have y := h.unrestricted_formula (coord (i,a)).contDiff ht
  unfold compensated at y
  simpa only [coord_apply,coordinate_generator] using y

end KacLandau.SDE
end
