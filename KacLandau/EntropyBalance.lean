import KacLandau.EntropyBalanceLimit

/-!
# Appendix A. Entropy balance for positive classical solutions

Both Fisher integrals are finite in space and time as consequences of the
equation, finite initial energy and positivity. No integrability of spatial
derivatives at infinity is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}

namespace Flow

variable (a : Flow γ ε χ T F)
include a

theorem angular_finite (ht : t ∈ Icc 0 T) (l : Label n) :
    Integrable (fun z => square l (rate γ ε χ l) (F z.1).val z.2) (cylinder n t) := by
  refine (a.integrated ht).1.mono_nonneg (a.square_meas ht l)
    (ae_of_all _ fun z => square_nn a.cut γ ε l ((F z.1).nonneg _)) (ae_of_all _ fun z => ?_)
  have p := (F z.1).nonneg z.2
  exact (single_le_sum (fun k _ => square_nn a.cut γ ε k p) (mem_univ l)).trans
    (le_add_of_nonneg_right (mul_nonneg a.heat_pos.le (thermal_nn p)))

theorem thermal_finite (ht : t ∈ Icc 0 T) :
    Integrable (fun z => thermal (F z.1).val z.2) (cylinder n t) := by
  refine ((a.integrated ht).1.div_const ε).mono_nonneg (a.thermal_meas ht)
    (ae_of_all _ fun z => thermal_nn ((F z.1).nonneg _)) (ae_of_all _ fun z => ?_)
  rw [le_div_iff₀ a.heat_pos,mul_comm]
  exact le_add_of_nonneg_left (sum_nonneg fun l _ => square_nn a.cut γ ε l ((F z.1).nonneg _))

theorem regular_ae (ht : t ∈ Icc 0 T) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), Regular γ ε χ (F s) := by
  have k : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ l,
      Integrable (square l (rate γ ε χ l) (F s).val) := by
    refine ae_all_iff.mpr fun l => ?_
    have i := a.angular_finite ht l
    unfold cylinder at i
    exact i.prod_right_ae
  filter_upwards [k,ae_restrict_mem measurableSet_Ioc] with s hs hst
  exact ⟨(a.pde.smooth s ⟨hst.1,hst.2.trans ht.2⟩).of_le (by decide),
    a.pos _ ⟨hst.1.le,hst.2.trans ht.2⟩,hs⟩

theorem finite (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => production γ ε χ (F s)) (Ioc 0 t) := by
  refine integrable_finsetSum _ fun l _ => ?_
  have i := a.angular_finite ht l
  unfold cylinder at i
  exact i.integral_prod_left

theorem heat_finite (ht : t ∈ Icc 0 T) : IntegrableOn (fun s => heat (F s)) (Ioc 0 t) := by
  have j := a.thermal_finite ht
  unfold cylinder at j
  exact j.integral_prod_left

theorem balance (ht : t ∈ Icc 0 T) :
    (F 0).entropy = (F t).entropy + (∫ s in Ioc 0 t, production γ ε χ (F s)) +
      ε * (∫ s in Ioc 0 t, heat (F s)) := by
  let A (l : Label n) (z : ℝ × Config n) := square l (rate γ ε χ l) (F z.1).val z.2
  let B (z : ℝ × Config n) := thermal (F z.1).val z.2
  have i (l) : Integrable (A l) ((volume.restrict (Ioc 0 t)).prod volume) :=
    a.angular_finite ht l
  have j : Integrable B ((volume.restrict (Ioc 0 t)).prod volume) := a.thermal_finite ht
  have e : (∫ z, (∑ l, A l z) + ε * B z ∂(volume.restrict (Ioc 0 t)).prod volume) =
      (F 0).entropy - (F t).entropy := (a.integrated ht).2
  rw [integral_add (integrable_finsetSum _ (fun l _ => i l)) (j.const_mul ε),
    integral_finsetSum _ (fun l _ => i l),integral_const_mul,integral_prod _ j] at e
  simp_rw [fun l => integral_prod (A l) (i l)] at e
  rw [← integral_finsetSum _ (fun l _ => (i l).integral_prod_left)] at e
  change (∫ s in Ioc 0 t, production γ ε χ (F s)) + ε * (∫ s in Ioc 0 t, heat (F s)) =
    (F 0).entropy - (F t).entropy at e
  linarith

end Flow

theorem balance_of_flows {P : ℕ → ℝ → PDF (Config n)}
    (a : ∀ m, Flow γ (radius m) χ T (P m)) (ht : t ∈ Icc 0 T) :
    Balance γ χ P t := fun m => ⟨(a m).heat_finite ht,(a m).balance ht⟩

end KacLandau.Barrier.Entropy
end
