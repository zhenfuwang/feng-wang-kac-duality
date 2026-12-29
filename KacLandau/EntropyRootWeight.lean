import KacLandau.EntropyRootChain

/-!
# Local integrability after removing the angular collision weight

The inverse square root of the rate is locally square integrable
throughout the range of exponents in the paper. We use the same
relative-velocity majorant as in the weak generator estimates.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {u : Config n → ℝ}

def weight (γ : ℝ) (l : Label n) (x : Config n) := √(fullRate γ l x)

def inverse (γ : ℝ) (l : Label n) (x : Config n) :=
  if ‖rel l x‖ = 0 then 0 else (weight γ l x)⁻¹

theorem weight_nn (γ : ℝ) (l : Label n) (x : Config n) : 0 ≤ weight γ l x := sqrt_nonneg _

theorem weight_pos (γ : ℝ) (l : Label n) {x : Config n} (b : ‖rel l x‖ ≠ 0) :
    0 < weight γ l x := by
  have h : 0 < n := l.1.pos
  exact sqrt_pos.mpr (div_pos (rpow_pos_of_pos (lt_of_le_of_ne' (norm_nonneg _) b) _)
    (by positivity))

theorem inverse_bound (lo : -3 ≤ γ) (hi : γ ≤ 1) (l : Label n) (x : Config n) :
    inverse γ l x ^ 2 ≤ (n * 8 * scale x ^ 3 * scale x ^ (2*n)) *
      KacLandau.envelope l.1 l.2.1 x := by
  have t := scale_pos x
  have z := singular_nn (rel l x)
  calc
    _ ≤ n * ‖rel l x‖ ^ (-γ) := by
      by_cases h : ‖rel l x‖ = 0
      · simp only [inverse,ite_eq_left h,zero_pow (by decide : 2 ≠ 0)]
        positivity
      rw [inverse,ite_eq_right h,inv_pow,weight,sq_sqrt (full_nn _ _ _),fullRate,inv_div,
        rpow_neg (norm_nonneg _),div_eq_mul_inv]
    _ ≤ n * (8 * scale x ^ 3 * (1 + singular (rel l x))) :=
      mul_le_mul_of_nonneg_left (power_scale _ _ (by linarith) (by linarith) _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (prod_decay_bound x)
        (show 0 ≤ n * 8 * scale x ^ 3 * scale x ^ (2*n) * (1 + singular (rel l x)) by positivity)
      rw [show n * 8 * scale x ^ 3 * scale x ^ (2*n) * (1 + singular (rel l x)) *
        (1 / scale x ^ (2 * n)) = n * (8 * scale x ^ 3 * (1 + singular (rel l x))) by
          field_simp] at h
      exact h.trans_eq (by unfold KacLandau.envelope rel; ring)

theorem inverse_meas (γ : ℝ) (l : Label n) : Measurable (inverse γ l) := by
  unfold inverse weight fullRate
  exact Measurable.ite (measurableSet_eq_fun (rel_cont l).norm.measurable measurable_const)
    measurable_const ((((rel_cont l).norm.measurable.pow_const γ).div_const _).sqrt.inv)

theorem inverse_test (lo : -3 ≤ γ) (hi : γ ≤ 1) (l : Label n)
    (d : Continuous u) (k : HasCompactSupport u) :
    MemLp (fun x => inverse γ l x * u x) 2 := by
  let b (x : Config n) := (n * 8 * scale x ^ 3 * scale x ^ (2*n)) * u x ^ 2
  have c : Continuous b := by unfold b; fun_prop
  have a : HasCompactSupport b := HasCompactSupport.intro k.isCompact
    fun x hx => by simp [b,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C,h⟩ := a.exists_bound_of_continuous c
  have j := (envelope_int l.1 l.2.1).bdd_mul c.aestronglyMeasurable (ae_of_all _ h)
  erw [memLp_two_iff_integrable_sq ((inverse_meas γ l).mul d.measurable).aestronglyMeasurable]
  refine j.mono_nonneg (((inverse_meas γ l).mul d.measurable).pow_const _).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun x => ?_)
  rw [Pi.mul_apply,mul_pow]
  exact (mul_le_mul_of_nonneg_right (inverse_bound lo hi l x) (sq_nonneg _)).trans_eq
    (by unfold b; ring)

def direction (γ : ℝ) (g : PDF (Config n)) (v : ScoreSpace g) (l : Label n) (x : Config n) :=
  (√(g x) * v.ofLp l x / 2) * inverse γ l x

theorem raw_mem (v : ScoreSpace g) (l : Label n) :
    MemLp (fun x => √(g x) * v.ofLp l x) 2 := by
  erw [memLp_two_iff_integrable_sq (g.meas.sqrt.mul (Lp.stronglyMeasurable (v.ofLp l)).measurable
    |>.aestronglyMeasurable)]
  simp only [Pi.mul_apply,mul_pow,sq_sqrt (g.nonneg _)]
  exact g.expect_int.mp (Lp.memLp (v.ofLp l)).integrable_sq

theorem direction_test (lo : -3 ≤ γ) (hi : γ ≤ 1) (v : ScoreSpace g) (l : Label n)
    (d : Continuous u) (k : HasCompactSupport u) :
    Integrable (fun x => direction γ g v l x * u x) := by
  refine (((raw_mem v l).integrable_mul (inverse_test lo hi l d k)).div_const 2).congr
    (ae_of_all _ fun x => ?_)
  simp only [direction,Pi.mul_apply]
  ring

end KacLandau.Barrier.Entropy.Root
end
