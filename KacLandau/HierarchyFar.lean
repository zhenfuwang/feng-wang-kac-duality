import KacLandau.HierarchyReduction

/-! # Diffusion coefficients and the drift away from the diagonal -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Rows
variable {T γ M L : ℝ} {f : Curve} {a : ScalarField} {R : ℕ} {i j : Fin R}

theorem power_sq {P : PDF Velocity} (s : Slice γ M L P) (d : i ≠ j) :
    Integrable (fun x => pairPower γ (x i - x j)) (law R P.prob) ∧
      (∫ x, pairPower γ (x i - x j) ∂law R P.prob) ≤ powerConst M L * L := by
  have l : -2 ≤ 2*γ+4 := by linarith [s.lo]
  have r : 2*γ+4 ≤ 6 := by linarith [s.hi]
  have k := r.trans (momentOrder_ge γ)
  let g (z : Velocity × Velocity) := pairPower γ (z.1-z.2)
  have m : Measurable g := (pairPower_meas γ).comp (measurable_fst.sub measurable_snd)
  obtain ⟨y,b⟩ := prod_bound (ν := P.prob) m.aestronglyMeasurable (fun _ => pairPower_nn _ _)
    ((s.lower_int k).const_mul (powerConst M L)) (ae_of_all _ (s.power l r))
  rw [integral_const_mul] at b
  exact ⟨(mp_pair P.prob d).integrable_comp_of_integrable y, (mp_int (mp_pair P.prob d) y).trans_le
    (b.trans (mul_le_mul_of_nonneg_left (s.lower_le k) (zero_le_one.trans (powerConst_ge s.one s.large))))⟩

theorem square_power (h : Horizon γ T M L f a) (d : i ≠ j)
    {J : ℝ → Config R → ℝ} (m : Joint J)
    (bd : ∀ t, 0 < t → ∀ x, J t x ^ 2 ≤ 4 * pairPower γ (x i - x j)) :
    Square f T J := by
  have l (t : ℝ) (ht : t ∈ Ioc 0 T) :
      MemLp (J t) 2 (law R (f t).prob) ∧
      (∫ x, J t x ^ 2 ∂law R (f t).prob) ≤ 4 * (powerConst M L * L) := by
    obtain ⟨r,s⟩ := power_sq (h.slice ⟨ht.1.le,ht.2⟩) d
    have u := (r.const_mul 4).mono_nonneg ((m.at_time ht.1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (bd t ht.1))
    refine ⟨(memLp_two_iff_integrable_sq (m.at_time ht.1).aestronglyMeasurable).mpr u,
      (integral_mono u (r.const_mul 4) (bd t ht.1)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left s (by norm_num)
  exact square_of_bound h.ref.toRegular m ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (l t ht).1)
    (B := fun _ => 4 * (powerConst M L * L)) (integrableOn_const measure_Ioc_lt_top.ne)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (l t ht).2)

def far (γ : ℝ) (k : Axis) (z : Velocity) := if ‖z‖ < 1 then 0 else drift γ z k
def close (γ : ℝ) (k : Axis) (z : Velocity) := if ‖z‖ < 1 then drift γ z k else 0

@[fun_prop] theorem far_meas (γ : ℝ) (k : Axis) : Measurable (far γ k) :=
  Measurable.ite (measurableSet_lt measurable_id.norm measurable_const) measurable_const (drift_meas γ k)

@[fun_prop] theorem close_meas (γ : ℝ) (k : Axis) : Measurable (close γ k) :=
  Measurable.ite (measurableSet_lt measurable_id.norm measurable_const) (drift_meas γ k) measurable_const

theorem diffusion_square (h : Horizon γ T M L f a) (d : i ≠ j) (k l : Axis) :
    Square f T (fun _ x => diffusion γ (x i - x j) k l) :=
  square_power h d (by unfold Joint; fun_prop) (fun _ _ _ => diffusion_sq _ _ _ _)

theorem far_square (h : Horizon γ T M L f a) (d : i ≠ j) (k : Axis) :
    Square f T (fun _ x => far γ k (x i - x j)) := by
  refine square_power h d (by unfold Joint; fun_prop) ?_
  intro t _ x
  by_cases e : ‖x i - x j‖ < 1
  · simpa only [far,e,↓reduceIte,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (pairPower_nn γ (x i - x j))
  have r := drift_sq h.ref.lower (x i-x j) k
  simpa only [far,e,↓reduceIte,localPow,Set.indicator_of_notMem
    (mt mem_ball_zero_iff.mp e),add_zero] using r

end KacLandau.Hierarchy.Rows
end
