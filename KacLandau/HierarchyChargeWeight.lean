import KacLandau.HierarchyKernelLimits

/-!
# The divergence of the exchange drift in Lemma 4.5

The charge kernel is the negative divergence of the smoothed drift.
The weight 1 + |v|² in Schur's estimate allows the interaction to grow
at infinity. The estimate is uniform as the smoothing tends to zero.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε : ℝ} {P : PDF Velocity}

def price (M L : ℝ) := 128 * (M * chargeConst) + 16 * L

theorem price_nn (s : Slice γ M L P) : 0 ≤ price M L := by
  unfold price
  have m := zero_le_one.trans s.one
  have l := zero_le_one.trans s.large
  have q := chargeConst_nn
  positivity

theorem charge_meas (γ ε : ℝ) : Measurable (charge γ ε) := by
  unfold charge pot kinetic
  fun_prop

theorem charge_swap (γ ε : ℝ) (x y : Velocity) :
    charge γ ε (x-y) = charge γ ε (y-x) := by
  simp only [charge,pot,kinetic,norm_sub_rev x y]

theorem charge_weight (s : Slice γ M L P) (e : ε ∈ Ioc 0 1) (v : Velocity) :
    Integrable (fun w => charge γ ε (v-w) * size w) P.prob ∧
    (∫ w, charge γ ε (v-w) * size w ∂P.prob) ≤ price M L * size v := by
  have b (z) := (charge_bounds z s.lo s.hi e.1).1
  let q (z : Velocity) := charge γ ε z * chi z
  have qn (z) : 0 ≤ q z := mul_nonneg (b z) (chi_pos _).le
  have a := charge_chi s.lo s.hi e.1 e.2
  have i : Integrable (fun w => q (v-w)) P.prob :=
    PDF.integrable_of_cap s.cap (a.1.comp_sub_left v)
  have d : (∫ w, q (v-w) ∂P.prob) ≤ M * chargeConst :=
    (PDF.local_le s.cap a.1 qn _).trans
      (mul_le_mul_of_nonneg_left a.2 (zero_le_one.trans s.one))
  have o : 4 ≤ momentOrder γ := (by norm_num : (4:ℝ) ≤ 6).trans (momentOrder_ge _)
  have j := s.lower_int o
  have h (w) : charge γ ε (v-w) * size w ≤
      (128 * size v) * q (v-w) + (16 * size v) * br 4 w := by
    have p := size_pos v
    have u := size_pos w
    rcases lt_or_ge ‖v-w‖ 1 with l|l
    · have r : size w ≤ 4 * size v := by
        have y := size_sub v (v-w)
        rw [sub_sub_cancel] at y
        have k : size (v-w) ≤ 2 := by unfold size kinetic; nlinarith [norm_nonneg (v-w)]
        nlinarith
      have k : charge γ ε (v-w) ≤ 32 * q (v-w) := by
        unfold q
        linarith only [mul_le_mul_of_nonneg_left (chi_lower l) (b (v-w))]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (br_pos _ _).le)
      exact (mul_le_mul k r u.le (mul_nonneg (by norm_num) (qn _))).trans_eq (by ring)
    have z : br (max γ 0) (v-w) ≤ 2 * size v * size w := by
      have y := br_mono (show max γ 0 ≤ 2 from
        max_le (s.hi.trans (by norm_num)) (by norm_num)) (v-w)
      rw [br_two] at y
      exact y.trans (size_sub _ _)
    have y := (charge_far s.lo s.hi e.1 e.2 l).trans
      (mul_le_mul_of_nonneg_left z (by norm_num))
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (qn _))
      ((mul_le_mul_of_nonneg_right y u.le).trans_eq ?_)
    rw [show (4:ℝ) = 2+2 by norm_num,br_add,br_two]
    ring
  have m := (charge_meas γ ε).comp ((measurable_const (a := v)).sub measurable_id)
  have t := ((i.const_mul (128 * size v)).add (j.const_mul (16 * size v)))
  have y : Integrable (fun w => charge γ ε (v-w) * size w) P.prob :=
    t.mono_nonneg (m.mul size_cont.measurable).aestronglyMeasurable
      (ae_of_all _ fun w => mul_nonneg (b _) (size_pos w).le) (ae_of_all _ h)
  refine ⟨y,(integral_mono y t h).trans ?_⟩
  rw [integral_add' (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]
  have p := size_pos v
  refine (add_le_add (mul_le_mul_of_nonneg_left d (by positivity))
    (mul_le_mul_of_nonneg_left (s.lower_le o) (by positivity))).trans_eq ?_
  unfold price
  ring

end KacLandau.Hierarchy.Exchange
end
