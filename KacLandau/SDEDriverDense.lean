import KacLandau.SDEDriverWiener

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}

private theorem span_Iic : IsCountablySpanning (range Iic : Set (Set ℝ)) := by
  refine ⟨fun n => Iic (n:ℝ),fun _ => mem_range_self _,eq_univ_of_forall fun r => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact mem_iUnion.mpr ⟨n,hn.le⟩

theorem pulse_inner (x : NoiseSpace n μ) (a : Pulse n Ω) :
    ⟪x,a.H μ⟫ = ∫ q in a.cell, ⟪x q,unitDir a.c⟫ ∂((volume : Measure ℝ).prod μ) := by
  rw [L2.inner_def,← integral_indicator a.cell_meas]
  apply integral_congr_ae
  filter_upwards [(a.vector_mem μ).coeFn_toLp] with q eq
  rw [Pulse.H,eq,Pulse.vector]
  by_cases h : q ∈ a.cell <;> simp [h]

/-- Positive-time Wiener pulses separate all square integrable channel
vectors on each bounded positive time interval. -/
theorem pulse_dense {x : NoiseSpace n μ} (h : ∀ a : Pulse n Ω, ⟪x,a.H μ⟫ = 0)
    (t : ℝ≥0) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod μ), z.1 ∈ Ioc (0:ℝ) t → x z = 0 := by
  let ν := (volume : Measure ℝ).prod μ
  have w (c : Channel n) : ∀ᵐ z ∂ν, z.1 ∈ Ioc (0:ℝ) t → ⟪x z,unitDir c⟫ = 0 := by
    let a : Pulse n Ω := ⟨t,univ,MeasurableSet.univ,c⟩
    let F (q : ℝ × Ω) := ⟪x q,unitDir c⟫
    have k : IntegrableOn F a.cell ν := by
      rw [← integrable_indicator_iff a.cell_meas]
      refine (L2.integrable_inner (𝕜 := ℝ) x (a.H μ)).congr ?_
      filter_upwards [(a.vector_mem μ).coeFn_toLp] with q eq
      rw [Pulse.H,eq,Pulse.vector]
      by_cases y : q ∈ a.cell <;> simp [y,F,a] at *
    have z : (∫ q in a.cell, F q ∂ν) = 0 := (pulse_inner x a).symm.trans (h a)
    have e : (inferInstance : MeasurableSpace (ℝ × Ω)) =
        MeasurableSpace.generateFrom (image2 (· ×ˢ ·)
          (range Iic : Set (Set ℝ)) {B : Set Ω | MeasurableSet B}) :=
      (generateFrom_eq_prod (borel_eq_generateFrom_Iic ℝ).symm
        MeasurableSpace.generateFrom_measurableSet span_Iic isCountablySpanning_measurableSet).symm
    have j : F =ᵐ[ν.restrict a.cell] 0 := by
      refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero k (fun A m _ =>
        Approx.extend_preimages id measurable_id k z e
          (isPiSystem_Iic.prod (show IsPiSystem {B : Set Ω | MeasurableSet B} from fun _ i _ j _ => MeasurableSet.inter i j)) ?_ A m)
      rintro _ ⟨_,⟨r,rfl⟩,B,mB,rfl⟩
      have mb : MeasurableSet B := mB
      rw [preimage_id,Measure.restrict_restrict (measurableSet_Iic.prod mb),inter_comm,
        Pulse.cell,prod_inter_prod,Ioc_inter_Iic]
      simp only [a,univ_inter]
      by_cases p : 0 ≤ min (t:ℝ) r
      · let b : Pulse n Ω := ⟨(min (t:ℝ) r).toNNReal,B,mb,c⟩
        have v := (pulse_inner x b).symm.trans (h b)
        simpa only [Pulse.cell,b,Real.coe_toNNReal _ p] using v
      · rw [Ioc_eq_empty_of_le (not_le.mp p).le]
        simp
    filter_upwards [(ae_restrict_iff' a.cell_meas).mp j] with z hz y
    exact hz ⟨y,mem_univ _⟩
  filter_upwards [ae_all_iff.mpr w] with z hz i
  ext c
  have k := hz c i
  simpa [unitDir,EuclideanSpace.inner_single_right] using k

theorem pulse_orthogonal {γ : ℝ} {X : ℝ≥0 → Ω → Config n}
    {m : ∀ t, StronglyMeasurable (X t)} (A : MartingaleSystem γ X m μ)
    {x : NoiseSpace n μ} (h : ∀ a : Pulse n Ω, ⟪x,a.H μ⟫ = 0)
    (a : Elementary n (Filtration.natural X m)) : ⟪x,A.source a⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(A.exposure_mem a).coeFn_toLp,pulse_dense h a.t] with z hz j
  rw [MartingaleSystem.source,hz,Elementary.exposure]
  by_cases v : z ∈ a.cell
  · have q := j ⟨lt_of_le_of_lt a.s.coe_nonneg v.1.1,v.1.2⟩
    simp [q]
  · simp [v]

end KacLandau.SDE.Driver
end
