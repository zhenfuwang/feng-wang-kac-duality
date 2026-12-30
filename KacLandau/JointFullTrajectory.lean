import KacLandau.JointFullViscous

/-! # Classical trajectories with a logarithmic slope bound -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

/-- The mixed time-space derivatives need only be continuous for positive time. -/
structure Trajectory {n : ℕ} (γ ε : ℝ) (χ : ℝ → ℝ) (T : ℝ)
    (F : ℝ → PDF (Config n)) : Prop where
  freq : Frequency γ ε χ n
  heat_pos : 0 < ε
  pde : ClassicalSolution γ ε χ T (fun s => (F s).val)
  rhs : ContinuousOn (fun z : ℝ × Config n =>
    regularized γ ε χ n (F z.1).val z.2) (Icc 0 T ×ˢ univ)
  pos : ∀ s ∈ Icc 0 T, ∀ x, 0 < F s x
  moment : Integrable energy (F 0).prob
  smooth : ∀ s ∈ Icc 0 T, ContDiff ℝ 3 (F s).val
  even : ∀ s ∈ Icc 0 T, ∀ i j, EvenPair i j (F s).val
  grad : ∀ i, ContinuousOn (fun z : ℝ × Config n => derivative (F z.1) i z.2)
    (Icc 0 T ×ˢ univ)
  mixed : ∀ i, ContinuousOn (fun z : ℝ × Config n =>
    dir (unit i) (regularized γ ε χ n (F z.1).val) z.2) (Ioc 0 T ×ˢ univ)
  differentiate : ∀ s ∈ Ioc 0 T, ∀ x i,
    HasDerivAt (fun t => derivative (F t) i x)
      (dir (unit i) (regularized γ ε χ n (F s).val) x) s

namespace Trajectory
variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}
variable (a : Trajectory γ ε χ T F)
include a

theorem rates (l : Label n) : Continuous (Barrier.rate γ ε χ l) :=
  (a.freq.smooth l.1 l.2.1).continuous

theorem entropy_cont : ContinuousOn (fun z : ℝ × Config n => Entropy.density (F z.1).val z.2)
    (Icc 0 T ×ˢ univ) :=
  a.pde.cont.mul (a.pde.cont.log (fun _ hz => (a.pos _ hz.1 _).ne'))

theorem rate_continuous : ContinuousOn (fun z : ℝ × Config n =>
    entropyRate γ ε χ (F z.1).val z.2) (Icc 0 T ×ˢ univ) :=
  ((a.pde.cont.log (fun _ hz => (a.pos _ hz.1 _).ne')).const_add 1).mul a.rhs

theorem fisher_cont : ContinuousOn (fun z : ℝ × Config n => density (F z.1) z.2)
    (Icc 0 T ×ˢ univ) :=
  continuousOn_finsetSum _ fun i _ =>
    ((a.grad i).pow 2).div a.pde.cont (fun _ hz => (a.pos _ hz.1 _).ne')

theorem prod_cont : ContinuousOn (fun z : ℝ × Config n =>
    variation (potential (F z.1).val) (regularized γ ε χ n (F z.1).val) z.2) (Ioc 0 T ×ˢ univ) := by
  have l := Set.prod_mono (Ioc_subset_Icc_self (a := (0:ℝ)) (b := T))
    (Subset.refl (univ : Set (Config n)))
  have k (i) : ContinuousOn (fun z : ℝ × Config n =>
      dir (unit i) (potential (F z.1).val) z.2) (Ioc 0 T ×ˢ univ) := by
    refine (((a.grad i).div a.pde.cont (fun _ hz => (a.pos _ hz.1 _).ne')).mono l).congr ?_
    intro z hz
    have p := a.pos _ (l hz).1
    apply (eq_div_iff (p z.2).ne').mpr
    rw [mul_comm]
    exact (log_derivative (a.smooth _ (l hz).1) p z.2 (unit i)).symm
  exact (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    (k i).mul (a.mixed i))).sub ((continuousOn_finsetSum _ fun i _ =>
      (k i).mul (k i)).mul (a.rhs.mono l))

omit a in
theorem thermal_eq (P : PDF (Config n)) : thermal P.val = density P := by
  funext x
  simp only [thermal,density,Fintype.sum_prod_type,Finset.sum_div,derivative,unit]

theorem heat_le_loss (s : ℝ) (x : Config n) :
    ε * density (F s) x ≤ Entropy.loss γ ε χ (F s).val x := by
  rw [Entropy.loss,thermal_eq]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => ?_)
  exact div_nonneg (mul_nonneg (a.freq.nn l.1 l.2.1 x) (sq_nonneg _)) ((F s).nonneg x)

end Trajectory
end KacLandau.JointFisher.Angular.Full
end
