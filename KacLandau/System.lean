import KacLandau.Space
import KacLandau.Exhaust

/-! # Conservation of total and single-particle energy -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau

variable {n : ℕ} {P Q : PDF (Config n)}

theorem single_energy (x : Config n) (i : Fin n) : kinetic (x i) ≤ energy x :=
  Finset.single_le_sum (f := fun j => kinetic (x j)) (fun _ _ => kinetic_nn _) (Finset.mem_univ i)

theorem norm_sq_le_energy (x : Config n) : ‖x‖ ^ 2 ≤ energy x := by
  have h : ‖x‖ ≤ √(energy x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      Real.le_sqrt_of_sq_le (single_energy x i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (energy_nn _))

def shell (n : ℕ) (r : ℝ) := {x : Config n | energy x ≤ r}

theorem shell_compact (n : ℕ) (r : ℝ) : IsCompact (shell n r) := by
  apply (isCompact_closedBall (0 : Config n) (√r)).of_isClosed_subset
    (isClosed_le energy_cont continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((norm_sq_le_energy x).trans hx)

def shells (n : ℕ) : Exhaust (Config n) where
  sets k := shell n k
  meas k := (shell_compact n k).measurableSet
  mono i j h x hx := (show energy x ≤ (i:ℝ) from hx).trans (Nat.cast_le.mpr h)
  finite _ := (shell_compact _ _).measure_lt_top
  cover := eq_univ_of_forall fun x => by
    obtain ⟨k,hk⟩ := exists_nat_gt (energy x)
    exact mem_iUnion.mpr ⟨k,hk.le⟩

def Radial (w : Test (Config n)) : Prop := ∀ x y, energy x = energy y → w x = w y

theorem shell_radial (n k : ℕ) : Radial (Test.ofSet ((shells n).meas k)) := by
  intro x y h
  change (shell n k).indicator (1 : Config n → ℝ) x = (shell n k).indicator 1 y
  by_cases t : energy y ≤ k <;> simp [Set.indicator,shell,h,t]

def shellEnergy (n k : ℕ) : Test (Config n) where
  val x := ((shells n).sets k).indicator (fun y => energy y / (k+1:ℝ)) x
  meas := (energy_cont.measurable.div_const _).indicator ((shells n).meas k)
  bound x := by
    by_cases hx : x ∈ (shells n).sets k
    · rw [indicator_of_mem hx]
      change energy x ≤ k at hx
      exact ⟨div_nonneg (energy_nn _) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith)⟩
    · simp [hx]

theorem shellEnergy_radial (n k : ℕ) : Radial (shellEnergy n k) := by
  intro x y h
  by_cases t : energy y ≤ k <;> simp [shellEnergy,shells,shell,Set.indicator,h,t]

theorem shellEnergy_eq (P : PDF (Config n)) (k : ℕ) :
    (∫ x, shellEnergy n k x ∂P.prob) =
      (∫ x in (shells n).sets k, P x * energy x) / (k+1:ℝ) := by
  rw [P.expect]
  change (∫ x, P x * ((shells n).sets k).indicator (fun y => energy y / (k+1:ℝ)) x) = _
  simp_rw [← indicator_mul_right, integral_indicator ((shells n).meas k),← mul_div_assoc,integral_div]

theorem conserve (h : ∀ w : Test (Config n), Radial w →
    (∫ x, w x ∂P.prob) = ∫ x, w x ∂Q.prob) (hq : NormalSystem Q) :
    Integrable energy P.prob ∧ (∫ x, energy x ∂P.prob) = 3 * n := by
  have v (x) := mul_nonneg (P.nonneg x) (energy_nn x)
  have i (k : ℕ) : IntegrableOn (fun x => P x * energy x) ((shells n).sets k) := by
    refine (P.int.mul_const (k:ℝ)).integrableOn.mono'
      (P.meas.mul energy_cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ((shells n).meas k)] with x hx
    rw [Real.norm_of_nonneg (v x)]
    exact mul_le_mul_of_nonneg_left hx (P.nonneg x)
  have e (k) : (∫ x in (shells n).sets k, P x * energy x) =
      ∫ x in (shells n).sets k, Q x * energy x := by
    have j := h _ (shellEnergy_radial n k)
    rwa [shellEnergy_eq,shellEnergy_eq,div_left_inj' (by positivity : (k+1:ℝ) ≠ 0)] at j
  obtain ⟨a,b⟩ := (shells n).recover (P.meas.mul energy_cont.measurable) v i
    (Q.expect_int.mp hq.energy_int) (fun x => mul_nonneg (Q.nonneg x) (energy_nn x)) e
  exact ⟨P.expect_int.mpr a,(P.expect energy).trans (b.trans
    ((Q.expect energy).symm.trans hq.energy_eq))⟩

theorem normal_of_exchangeable (p : Exchangeable P.prob)
    (i : Integrable energy P.prob) (e : (∫ x, energy x ∂P.prob) = 3 * n) :
    NormalSystem P := by
  have j (a : Fin n) : Integrable (fun x => kinetic (x a)) P.prob := by
    refine i.mono' (kinetic_cont.measurable.comp (measurable_pi_apply a)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (kinetic_nn _)]
    exact single_energy _ _
  refine ⟨j,fun a => ?_⟩
  have h (b : Fin n) : (∫ x, kinetic (x b) ∂P.prob) = ∫ x, kinetic (x a) ∂P.prob := by
    simpa only [Function.comp_apply,Equiv.swap_apply_left] using
      mp_int (p (Equiv.swap a b)) (j a)
  unfold energy total at e
  rw [integral_finsetSum _ (fun b _ => j b),Finset.sum_eq_card_nsmul (fun b _ => h b),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] at e
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt a.pos)) e

end KacLandau
end
