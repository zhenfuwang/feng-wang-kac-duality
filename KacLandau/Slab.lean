import KacLandau.Charge

/-! # A density cap prevents concentration near any line -/

noncomputable section
open Set MeasureTheory Metric
namespace KacLandau

abbrev Plane := Fin 2 → ℝ

def insertAxis (j : Axis) (z : ℝ × Plane) : Velocity :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm z)

theorem insert_mp (j : Axis) : MeasurePreserving (insertAxis j) volume volume :=
  (PiLp.volume_preserving_toLp Axis).comp
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm)

theorem insert_same (j : Axis) (t : ℝ) (x : Plane) : insertAxis j (t,x) j = t :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j t x

theorem insert_other (j : Axis) (t : ℝ) (x : Plane) (k : Fin 2) :
    insertAxis j (t,x) (j.succAbove k) = x k :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j t x k

def box := closedBall (0 : Plane) 4

theorem box_meas : MeasurableSet box := measurableSet_closedBall

theorem box_finite : volume box ≠ ⊤ := measure_closedBall_lt_top.ne

theorem insert_mem_box (j : Axis) (t : ℝ) (x : Plane) (h : ‖insertAxis j (t,x)‖ ≤ 4) : x ∈ box := by
  apply mem_closedBall_zero_iff.mpr
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr fun k => ?_
  rw [Real.norm_eq_abs,← insert_other j t x k]
  exact (axis_bound _ _).trans h

def slab (i j : Axis) (u : ℝ → ℝ) (d : ℝ) :=
  {w : Velocity | ‖w‖ ≤ 4 ∧ |w j - u (w i)| ≤ d}

variable {i j : Axis} {u : ℝ → ℝ} {d M : ℝ}

theorem slab_meas (m : Measurable u) : MeasurableSet (slab i j u d) := by
  unfold slab
  exact (measurableSet_le measurable_id.norm measurable_const).inter
    (measurableSet_le (show Measurable (fun w : Velocity => |w j-u (w i)|) by fun_prop) measurable_const)

theorem slab_finite : volume (slab i j u d) ≠ ⊤ :=
  ((measure_mono (show slab i j u d ⊆ closedBall (0:Velocity) 4 from
    fun _ h => mem_closedBall_zero_iff.mpr h.1)).trans_lt measure_closedBall_lt_top).ne

theorem slab_inner (a : i ≠ j) (b : 0 < d) (x : Plane) :
    (∫ t, (slab i j u d).indicator (1 : Velocity → ℝ) (insertAxis j (t,x))) ≤
      box.indicator (fun _ => 2*d) x := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq a
  by_cases hx : x ∈ box
  · rw [indicator_of_mem hx]
    let s := Icc (u (x k) - d) (u (x k) + d)
    have y : MeasurableSet s := measurableSet_Icc
    have e : (∫ t, s.indicator (1 : ℝ → ℝ) t) = 2*d := by
      rw [integral_indicator_one y,Real.volume_real_Icc,max_eq_left (by linarith)]
      ring
    refine le_trans (b := ∫ t, s.indicator (1 : ℝ → ℝ) t) ?_ e.le
    refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)
      ((integrable_indicator_iff y).mpr (integrableOn_const measure_Icc_lt_top.ne))
      (ae_of_all _ fun t => ?_)
    dsimp only
    by_cases h : insertAxis j (t,x) ∈ slab i j u d
    · have q := h.2
      rw [insert_same,← hk,insert_other,abs_le] at q
      have ht : t ∈ s := ⟨by linarith [q.1],by linarith [q.2]⟩
      rw [indicator_of_mem h,indicator_of_mem ht]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  rw [indicator_of_notMem hx]
  have e (t : ℝ) : insertAxis j (t,x) ∉ slab i j u d := fun h => hx (insert_mem_box _ t x h.1)
  simp only [indicator_of_notMem (e _),integral_zero,le_refl]

theorem slab_volume (a : i ≠ j) (b : 0 < d) (m : Measurable u) :
    volume.real (slab i j u d) ≤ volume.real box * (2*d) := by
  have h : Integrable ((slab i j u d).indicator (1 : Velocity → ℝ)) :=
    (integrable_indicator_iff (slab_meas m)).mpr (integrableOn_const slab_finite)
  have k : Integrable (((slab i j u d).indicator (1 : Velocity → ℝ)) ∘ insertAxis j)
      ((volume : Measure ℝ).prod volume) := (insert_mp j).integrable_comp_of_integrable h
  erw [← integral_indicator_one (slab_meas m),← mp_int (insert_mp j) h,integral_prod_symm _ k]
  have t : Integrable (box.indicator (fun _ => 2*d)) :=
    (integrable_indicator_iff box_meas).mpr (integrableOn_const box_finite)
  exact (integral_mono k.integral_prod_right t (slab_inner a b)).trans_eq
    (integral_indicator_const _ box_meas)

def width (M : ℝ) := 1 / (8*M*(1+volume.real box))

theorem width_pos (h : 1 ≤ M) : 0 < width M := by
  have k : 0 ≤ volume.real box := measureReal_nonneg
  have := zero_lt_one.trans_le h
  unfold width
  positivity

theorem slab_prob {P : PDF Velocity} (h : 1 ≤ M) (b : ∀ᵐ x, P x ≤ M)
    (a : i ≠ j) (m : Measurable u) :
    P.prob.real (slab i j u (width M)) ≤ 1/4 := by
  have k := zero_lt_one.trans_le h
  have n : 0 ≤ volume.real box := measureReal_nonneg
  rw [P.real_apply (slab_meas m)]
  refine (setIntegral_mono_ae P.int.integrableOn
    (integrableOn_const (C := M) slab_finite) b).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (slab_volume a (width_pos h) m) k.le).trans ?_
  unfold width
  field_simp
  linarith

end KacLandau
end
