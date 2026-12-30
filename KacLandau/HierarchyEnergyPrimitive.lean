import KacLandau.HierarchyEnergyLower

/-! # Dual primitives and a uniform integrable lower bound -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Difference

variable {D T t : ℝ} {F G B : ℝ → ℝ}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ → V →L[ℝ] ℝ}

def primitive {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) (g : ℝ → X)
    (s : ℝ) := -(∫ u in Ioc s T, g u)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : ℝ → X}

theorem after (h : T ≤ t) : primitive T g t = 0 := by
  simp [primitive,Ioc_eq_empty_of_le h]

theorem gap (i : IntegrableOn g (Ioc D T)) (h : t ∈ Icc D T) {y : ℝ} (a : t ≤ y) :
    primitive T g y - primitive T g t = ∫ u in Ioc t (min y T), g u := by
  have k := i.mono_set (Ioc_subset_Ioc h.1 (le_refl T))
  rcases le_total y T with e|e
  · rw [min_eq_left e]
    have b := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl y)) measurableSet_Ioc
      (k.mono_set (Ioc_subset_Ioc le_rfl e)) (k.mono_set (Ioc_subset_Ioc a le_rfl))
    rw [Ioc_union_Ioc_eq_Ioc a e] at b
    rw [primitive,primitive,b]
    abel
  rw [min_eq_right e,after e,primitive,zero_sub,neg_neg]

theorem primitive_deriv [CompleteSpace X] (dt : D < T) (i : IntegrableOn g (Ioc D T)) :
    ∀ᵐ x ∂volume.restrict (Ioc D T), HasDerivAt (primitive T g) (g x) x := by
  have d := ((intervalIntegrable_iff_integrableOn_Ioc_of_le dt.le).mpr i).ae_hasDerivAt_integral
  rw [uIcc_of_le dt.le] at d
  filter_upwards [ae_restrict_of_ae d,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ x, x ≠ T by simp [ae_iff])] with x hx ht ne
  refine (hx (Ioc_subset_Icc_self ht) T (right_mem_Icc.mpr dt.le)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (lt_of_le_of_ne ht.2 ne)] with y hy
  rw [primitive,intervalIntegral.integral_symm,intervalIntegral.integral_of_le (le_of_lt hy)]

end

theorem primitive_int (dt : D < T) (i : IntegrableOn G (Ioc D T)) :
    IntervalIntegrable (primitive T G) volume D (T+1) := by
  have c : ContinuousOn (primitive T G) (Icc D T) := by
    have k := intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc).mpr i)
    refine (k.add (continuousOn_const (c := primitive T G D))).congr ?_
    intro x hx
    have s := gap i (left_mem_Icc.mpr dt.le) hx.1
    rw [min_eq_left hx.2] at s
    exact sub_eq_iff_eq_add.mp s
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le dt.le |>.mpr
    (c.integrableOn_Icc)).trans
  exact (show IntervalIntegrable (fun _ => (0:ℝ)) volume T (T+1) from intervalIntegrable_const).congr_ae (by
    rw [uIoc_of_le (lt_add_one T).le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (after (g := G) ht.1.le).symm)

def square (R : ℝ → V →L[ℝ] ℝ) (x : ℝ) := ‖R x‖^2

def tangent (T : ℝ) (R : ℝ → V →L[ℝ] ℝ) (w : V) (t : ℝ) :=
  2 * primitive T R t w + primitive T (square R) t

theorem tangent_lower (i : IntegrableOn R (Ioc D T)) (k : IntegrableOn (square R) (Ioc D T))
    (ht : t ∈ Icc D T) (w : V) (j : ℕ) :
    -‖w‖^2 ≤ diff (tangent T R w) j t := by
  let y := t + radius j
  have hy : t ≤ y := le_add_of_nonneg_right (radius_pos j).le
  let S := Ioc t (min y T)
  have sub : S ⊆ Ioc D T := Ioc_subset_Ioc ht.1 (min_le_right _ _)
  have u := (i.mono_set sub).integrable
  have v := (k.mono_set sub).integrable
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have b := L.integrable_comp u
  have e : (∫ _ in S, -‖w‖^2) ≤ ∫ x in S, 2*L (R x) + square R x := by
    refine integral_mono (integrableOn_const measure_Ioc_lt_top.ne) ((b.const_mul 2).add v) fun x => ?_
    have r := (neg_le_abs (R x w)).trans ((Real.norm_eq_abs _).symm.le.trans ((R x).le_opNorm w))
    change -‖w‖^2 ≤ 2*R x w + ‖R x‖^2
    nlinarith only [r,sq_nonneg (‖R x‖ - ‖w‖)]
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (le_min hy ht.2),smul_eq_mul,
    integral_add (b.const_mul 2) v,integral_const_mul,L.integral_comp_comm u] at e
  have r : min y T - t ≤ radius j := by linarith [min_le_left y T,show y = t + radius j from rfl]
  rw [diff,le_div_iff₀ (radius_pos j)]
  refine le_trans (mul_le_mul_of_nonpos_left r (neg_nonpos.mpr (sq_nonneg _))) ?_
  rw [mul_comm]
  refine e.trans_eq ?_
  change 2 * L (∫ x in Ioc t (min y T), R x) + (∫ x in Ioc t (min y T), square R x) = _
  rw [← gap i ht hy,← gap k ht hy,map_sub]
  simp only [tangent,L,ContinuousLinearMap.apply_apply,y]
  ring

end KacLandau.Hierarchy.Difference
end
