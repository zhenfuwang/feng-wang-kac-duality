import KacLandau.SDEInitial

/-!
# Sampling the discrete collision clock with a Wiener process

The cumulative distribution function turns every unit Brownian increment
into a uniform draw. We only need interval probabilities strictly inside
the unit interval, so no generalized inverse is required.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace KacLandau.SDE.Approx

abbrev normal := gaussianReal 0 1

def draw (z : ℝ) := normal.real (Iic z)

private theorem diff {x y : ℝ} (h : x ≤ y) :
    normal.real (Ioc x y) = draw y - draw x := by
  have eq : Ioc x y = Iic y \ Iic x := by ext; simp [and_comm]
  rw [eq,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  rfl

theorem draw_strict : StrictMono draw := by
  intro x y h
  rw [← sub_pos,← diff h.le]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro e
  have u := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero e
  rw [Real.volume_Ioc] at u
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' u

theorem draw_cont : Continuous draw := by
  let : NullSingletonClass normal :=
    ⟨fun x => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Iic (x+1)) normal :=
    (integrable_const 1).integrableOn
  have c := h.continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (show x < x+1 by linarith))
  unfold draw
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using c

theorem draw_range {p : ℝ} (h : p ∈ Ioo (0:ℝ) 1) : p ∈ range draw := by
  have u : Tendsto draw atTop (𝓝 1) := by
    unfold draw
    simpa [Measure.real,Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop normal)
  have d : Tendsto (fun x => normal.real (Ici x)) atBot (𝓝 1) := by
    simpa [Measure.real,Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot normal)
  obtain ⟨b,hb⟩ := (u.eventually (lt_mem_nhds h.2)).exists
  obtain ⟨a,ha⟩ := (d.eventually (lt_mem_nhds (show 1-p < 1 by linarith [h.1]))).exists
  refine intermediate_value_univ (a-1) b draw_cont ⟨?_,hb.le⟩
  refine (measureReal_mono (μ := normal) (s₁ := Iic (a-1)) (s₂ := (Ici a)ᶜ) ?_).trans ?_
  · intro x hx
    simp only [mem_compl_iff,mem_Ici,not_le]
    exact lt_of_le_of_lt hx (by linarith)
  · rw [measureReal_compl measurableSet_Ici,probReal_univ]
    change 1-p < normal.real (Ici a) at ha
    linarith

theorem draw_interval {p q : ℝ} (hp : 0 < p) (hq : q < 1) (h : p ≤ q) :
    normal.real (draw ⁻¹' Ioc p q) = q-p := by
  obtain ⟨x,rfl⟩ := draw_range (p := p) ⟨hp,h.trans_lt hq⟩
  obtain ⟨y,rfl⟩ := draw_range (p := q) ⟨hp.trans_le h,hq⟩
  have e : draw ⁻¹' Ioc (draw x) (draw y) = Ioc x y := by
    ext
    simp [draw_strict.lt_iff_lt,draw_strict.le_iff_le]
  rw [e,diff (draw_strict.le_iff_le.mp h)]

end KacLandau.SDE.Approx
end
