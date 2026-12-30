import KacLandau.HierarchyProjectionSequence

/-! # Extending the projected field by zero on the initial interval -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
namespace Frame

variable (F : Frame γ δ T f a v n m)

def extendProj (t : ℝ) := (Icc δ T).indicator F.proj t

theorem joint_proj (h : Regular f a) (k : F.Projection F.coeff) :
    Rows.Joint F.extendProj := by
  have b (i) : Measurable ((Icc δ T).indicator (F.coeff i)) := by
    have c := (k.ac i).continuousOn
    rw [uIcc_of_le F.lt.le] at c
    classical
    convert c.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Icc using 1
    funext t
    by_cases ht : t ∈ Icc δ T <;> simp [ht]
  have d := Rows.joint_tensor h n
  unfold Rows.Joint at *
  have y : Measurable (fun z : ℝ × Config n =>
      ∑ i, ((Icc δ T).indicator (F.coeff i)) (posTime z.1) * (F.u i).test (posTime z.1) z.2) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact ((b i).comp (measurable_subtype_coe.comp (posTime_meas.comp measurable_fst))).mul
      (((product (F.u i).g).meas.comp measurable_snd).div d)
  convert y using 1
  funext z
  by_cases hz : (posTime z.1 : ℝ) ∈ Icc δ T <;> simp [extendProj,proj,sol,hz]

theorem lp_proj (t : ℝ) : MemLp (F.extendProj t) 2 (law n (f t).prob) := by
  by_cases ht : t ∈ Icc δ T
  · rw [extendProj,indicator_of_mem ht]
    exact F.lp _ ht
  simp [extendProj,ht]

theorem cap_proj (h : Regular f a) (k : F.Projection F.coeff)
    (sp : Rows.Spatial f T v) (cap : Cap (times T) volume (lift f (v n)) A) :
    Cap (times T) volume (lift f F.extendProj) A := by
  unfold times at *
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at cap ⊢
  have u := F.joint_proj h k
  refine ⟨Rows.lift_meas h u,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact lift_slice f _ t (u.at_time ht.1) (F.lp_proj t)
  filter_upwards [cap.bound,ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp
    (F.pythagoras _ k sp))] with t ht e
  rw [lift_mass] at ht ⊢
  by_cases m : t ∈ Icc δ T
  · have s := e m
    rw [F.energy_eq _ k m] at s
    simp only [extendProj,indicator_of_mem m]
    exact ((le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans_eq s).trans ht
  simp [extendProj,m,sq_nonneg]

end Frame

def System.project (D : System f T n) (l : LocalLimit γ T f a v n) (j : ℕ) :=
  (D.frames l j).extendProj

include e in
theorem Exhaustive.strong (sp : Rows.Spatial f T v)
    (cap : Cap (times T) volume (lift f (v n)) A) :
    ∀ᵐ t ∂times T, Tendsto (fun j =>
      normSq (f t).prob (v n t - D.project l j t)) atTop (𝓝 0) := by
  have d := e.dense l sp cap.slices
  unfold times at d ⊢
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at d ⊢
  filter_upwards [d,ae_restrict_mem measurableSet_Ioc] with t ht it
  refine ht.congr' ?_
  filter_upwards [D.starts.eventually (gt_mem_nhds it.1)] with j hj
  simp only [System.project,Frame.extendProj,indicator_of_mem
    (show t ∈ Icc (D.δ j) T from ⟨le_of_lt hj,it.2⟩)]
  rfl

end KacLandau.Hierarchy.Bridge
end
