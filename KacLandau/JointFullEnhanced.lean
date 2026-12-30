import KacLandau.JointFullMonotone
import KacLandau.ParabolicSpaceGaussian

/-! # Fisher monotonicity for the enhanced classical solution -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier Barrier.Entropy

open scoped ContDiff
open Parabolic.Interior
variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}

theorem enhanced_trajectory (a : Enhanced γ ε χ (fun t => (F t).val))
    (h : Frequency γ ε χ n) (p : 0 < ε) (m : Integrable energy (F 0).prob)
    (b : ∀ t ≥ 0, ∀ x, 0 < F t x) (e : ∀ t ≥ 0, Exchangeable (F t).prob) (T : ℝ) :
    Trajectory γ ε χ T F := by
  have y : Icc 0 T ×ˢ (univ : Set (Config n)) ⊆ Ici 0 ×ˢ univ :=
    Set.prod_mono Icc_subset_Ici_self (Subset.refl _)
  exact ⟨h,p,a.classical T,a.rhs.mono y,fun t ht => b t ht.1,m,
    fun t ht => (a.smooth t ht.1).of_le (by norm_cast),
    fun t ht => pair_even (a.smooth t ht.1).continuous (e t ht.1),
    fun i => (a.gradient (unit i)).mono y,
    fun i => (a.mixed (unit i)).mono (Set.prod_mono Ioc_subset_Ioi_self (Subset.refl _)),
    fun t ht x i => a.differentiate t ht.1 x (unit i)⟩

theorem enhanced_antitone (a : Enhanced γ ε χ (fun t => (F t).val))
    (h : Frequency γ ε χ n) (p : 0 < ε) (m : Integrable energy (F 0).prob)
    (b : ∀ t ≥ 0, ∀ x, 0 < F t x) (e : ∀ t ≥ 0, Exchangeable (F t).prob) :
    AntitoneOn (fun t => (F t).jointFisher) (Ici 0) := by
  intro s hs t ht r
  exact (enhanced_trajectory a h p m b e t).antitone ⟨hs,r⟩ ⟨ht,le_rfl⟩ r

theorem constant_solution (γ ε : ℝ) (χ : ℝ → ℝ) (T M : ℝ) :
    ClassicalSolution γ ε χ T (fun (_ : ℝ) (_ : Config n) => M) := by
  refine ⟨continuousOn_const,⟨|M|,fun _ _ _ => le_rfl⟩,fun _ _ => contDiff_const,?_⟩
  intro s hs x
  rw [regularized_angular γ ε χ contDiff_const]
  simpa [angular_eq _ _ _ (show ContDiff ℝ 2 (fun _ : Config n => M) from contDiff_const),
    curvature,laplacian] using hasDerivAt_const s M

theorem enhanced_cap (a : Enhanced γ ε χ (fun t => (F t).val))
    (p : 0 < ε) (q : ∀ s, 0 ≤ χ s) {M : ℝ} (b : ∀ x, F 0 x ≤ M) :
    ∀ t ≥ 0, ∀ x, F t x ≤ M :=
  fun t ht => (a.classical t).comparison (constant_solution γ ε χ t M)
    p.le q b (right_mem_Icc.mpr ht)

theorem initial_moment {P : PDF (Config n)} {A : ℝ}
    (b : ∀ x, P x ≤ A * Equilibrium.law.tensor n x) : Integrable energy P.prob := by
  have m := initial_energy (Q := Equilibrium.law) ⟨1,1,one_pos,fun _ => by simp⟩ n
  have j := ((Equilibrium.law.tensor n).expect_int.mp m).const_mul A
  refine P.expect_int.mpr (j.mono_nonneg
    (P.meas.mul energy_cont.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (P.nonneg _) (energy_nn x)) ?_)
  refine ae_of_all _ fun x => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b x) (energy_nn x)

end KacLandau.JointFisher.Angular.Full
end
