import KacLandau.Entropy
import KacLandau.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Configurations of velocities in three dimensions -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

abbrev Axis := Fin 3
abbrev Velocity := EuclideanSpace ℝ Axis
abbrev Config (n : ℕ) := Fin n → Velocity

def kinetic (v : Velocity) := ‖v‖ ^ 2
def energy {n : ℕ} (x : Config n) := total kinetic x
def sqCost {n : ℕ} (z : Config n × Config n) := ∑ i, ‖z.1 i - z.2 i‖ ^ 2

def wasserstein₂ {k : ℕ} (P Q : PDF (Config k)) := transport sqCost P.prob Q.prob

theorem kinetic_nn (v) : 0 ≤ kinetic v := sq_nonneg _
theorem energy_nn {n : ℕ} (x : Config n) : 0 ≤ energy x :=
  by unfold energy total; exact sum_nonneg fun i _ => kinetic_nn _

@[fun_prop] theorem kinetic_cont : Continuous kinetic := by unfold kinetic; fun_prop
@[fun_prop] theorem energy_cont {n : ℕ} : Continuous (energy (n := n)) := by
  unfold energy total; fun_prop

theorem gaussian_int (a : ℝ) (ha : 0 < a) :
    Integrable (fun v => Real.exp (-(a * kinetic v))) := by
  have h := (PiLp.volume_preserving_ofLp Axis).integrable_comp_of_integrable
    (Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ x => Real.exp (-a * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq ha))
  convert! h using 1
  funext v
  simp [kinetic,EuclideanSpace.norm_sq_eq,← Real.exp_sum,mul_sum,sum_neg_distrib]

theorem sqCost_le {k : ℕ} (z : Config k × Config k) :
    sqCost z ≤ 2 * (energy z.1 + energy z.2) := by
  unfold sqCost energy total kinetic
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le (z.1 i) (z.2 i)) 2).trans (by
      nlinarith [sq_nonneg (‖z.1 i‖ - ‖z.2 i‖)])

structure NormalEnergy (f : PDF Velocity) : Prop where
  int : Integrable kinetic f.prob
  eq : ∫ x, kinetic x ∂f.prob = 3

structure NormalSystem {n : ℕ} (P : PDF (Config n)) : Prop where
  int : ∀ i, Integrable (fun x => kinetic (x i)) P.prob
  eq : ∀ i, ∫ x, kinetic (x i) ∂P.prob = 3

variable {n k : ℕ} {P : PDF (Config n)} {f : PDF Velocity}

theorem NormalEnergy.tensor (h : NormalEnergy f) (n : ℕ) : NormalSystem (f.tensor n) := by
  constructor
  · intro i
    rw [PDF.prob_tensor]
    exact (mp_eval f.prob i).integrable_comp_of_integrable h.int
  · intro i
    rw [PDF.prob_tensor]
    exact (mp_int (mp_eval f.prob i) h.int).trans h.eq

theorem NormalSystem.energy_int (h : NormalSystem P) : Integrable energy P.prob :=
  by unfold energy total; exact integrable_finsetSum _ (fun i _ => h.int i)

theorem NormalSystem.energy_eq (h : NormalSystem P) : ∫ x, energy x ∂P.prob = 3 * n := by
  unfold energy total
  rw [integral_finsetSum _ (fun i _ => h.int i)]
  simp [h.eq,mul_comm]

theorem NormalSystem.first (h : NormalSystem P) (f : PDF Velocity) (hk : k ≤ n) :
    NormalSystem (P.marginal f k) := by
  have z := P.mp_marginal f hk
  have m (i : Fin k) : Measurable (fun x : Config k => kinetic (x i)) := by fun_prop
  constructor
  · exact fun i => (z.integrable_comp (m i).aestronglyMeasurable).mp (h.int _)
  · exact fun i => (int_mp z (m i)).symm.trans (h.eq _)

theorem NormalEnergy.log_int (h : NormalEnergy f) {M : ℝ} (hm : 1 ≤ M) (hf : ∀ᵐ x, f x ≤ M) :
    Integrable (fun x => Real.log (f x)) f.prob :=
  f.log_int hm hf kinetic_nn h.int (by simpa using gaussian_int 1 one_pos)

end KacLandau
end
