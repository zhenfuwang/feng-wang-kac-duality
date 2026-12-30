import KacLandau.JointFisherClassical
import KacLandau.EntropyWeakRiesz

/-! # Compact test fields in the probability-weighted Hilbert space -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open MaxwellMolecules
open scoped RealInnerProductSpace

/-- Flatten the particle and axis indices to use the Euclidean Hilbert norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Index n)
abbrev Scores (P : PDF (Config n)) := Lp (Vec n) 2 P.prob

def flatten : Config n →L[ℝ] Vec n := LinearMap.toContinuousLinearMap {
  toFun := fun x => WithLp.toLp 2 (fun i => coord i x)
  map_add' := by intro x y; ext; simp
  map_smul' := by intro r x; ext; simp }

def assemble : Vec n →L[ℝ] Config n := LinearMap.toContinuousLinearMap {
  toFun := fun y => ∑ i, y i • unit i
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r x; simp [Finset.smul_sum,mul_smul] }

@[simp] theorem flatten_apply (i : Index n) (x : Config n) : flatten x i = coord i x := rfl

theorem flatten_assemble (y : Vec n) : flatten (assemble y) = y := by
  ext i
  rw [flatten_apply]
  change coord i (∑ j, y j • unit j) = y i
  rw [map_sum,Finset.sum_eq_single i]
  · simp [unit,basis_apply]
  · intro j _ h
    by_cases e : i.1 = j.1
    · have d : i.2 ≠ j.2 := fun w => h (Prod.ext e w).symm
      simp [unit,basis_apply,e,d]
    simp [unit,e]
  simp

theorem flatten_norm (x : Config n) : ‖flatten x‖^2 = energy x := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,energy_sum]
  simp [sq]

namespace Field
variable (P : PDF (Config n)) (v : Field n)

theorem mem : MemLp (flatten ∘ v.val) 2 P.prob :=
  (flatten.continuous.comp v.smooth.continuous).memLp_of_hasCompactSupport
    (v.support.comp_left (map_zero _))

def image : Scores P := (v.mem P).toLp _

theorem image_ae : (v.image P : Config n → Vec n) =ᵐ[P.prob] (flatten ∘ v.val) :=
  (v.mem P).coeFn_toLp

theorem image_norm : ‖v.image P‖ ^ 2 = ∫ x, energy (v.val x) ∂P.prob := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [v.image_ae P] with x r
  rw [r,real_inner_self_eq_norm_sq]
  exact flatten_norm _

theorem energy_int : Integrable (fun x => energy (v.val x)) P.prob := by
  simp_rw [← flatten_norm]
  exact (memLp_two_iff_integrable_sq_norm (v.mem P).1).mp (v.mem P)

theorem div_int : Integrable (div v) P.prob := by
  have i := (integrand_cont v).integrable_of_hasCompactSupport (μ := P.prob)
    (integrand_support v)
  refine ((i.add (v.energy_int P)).const_mul (1/2)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply,integrand]
  ring

def average := ∫ x, div v x ∂P.prob

theorem objective : (∫ x, integrand v x ∂P.prob) = 2 * v.average P - ‖v.image P‖^2 := by
  rw [image_norm,average]
  simp only [integrand,integral_sub ((v.div_int P).const_mul 2) (v.energy_int P),
    integral_const_mul]

end Field
end JointFisher

end KacLandau
end
