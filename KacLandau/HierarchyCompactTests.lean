import KacLandau.HierarchyCompact

/-!
# Extending weak convergence to the L¹ in time, L² in space tests

Truncate only in time, at a threshold for the spatial L² norm of the test.
The uniform slice bound controls the discarded integral independently of
the sequence index.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Compactness

variable {X : Type*} [MeasurableSpace X] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ν : Measure X} [SFinite ν] {u g : ℝ × X → ℝ} {B : ℝ}

structure MixedTest (μ : Measure ℝ) (ν : Measure X) (g : ℝ × X → ℝ) : Prop where
  meas : AEStronglyMeasurable g (μ.prod ν)
  slices : ∀ᵐ t ∂μ, MemLp (fun x => g (t,x)) 2 ν
  norm : Integrable (fun t => √(mass ν g t)) μ

omit [IsFiniteMeasure μ] in
theorem pairing (h : Cap μ ν u B) (p : MixedTest μ ν g) :
    Integrable (pairAt ν u g) μ ∧
      ∀ᵐ t ∂μ, ‖pairAt ν u g t‖ ≤ |B| * √(mass ν g t) := by
  have b : ∀ᵐ t ∂μ, ‖pairAt ν u g t‖ ≤ |B| * √(mass ν g t) := by
    filter_upwards [h.slices,p.slices,h.bound] with t hu hg hb
    have k := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := fun x => u (t,x)) (g := fun x => g (t,x)) (μ := ν)
      (by simpa only [ENNReal.ofReal_ofNat] using hu)
      (by simpa only [ENNReal.ofReal_ofNat] using hg)
    have q := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_sq_eq_abs] at q
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg _))
    unfold pairAt mass
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using k
  exact ⟨(p.norm.const_mul _).mono' (h.meas.mul p.meas).integral_prod_right' b,b⟩

def cut (s : Set ℝ) (g : ℝ × X → ℝ) := (Prod.fst ⁻¹' s).indicator g

omit [IsFiniteMeasure μ] in
theorem cut_error (h : Cap μ ν u B) (p : MixedTest μ ν g)
    (s : Set ℝ) (hs : MeasurableSet s) :
    dist (∫ t, pairAt ν u g t ∂μ) (∫ t, pairAt ν u (cut s g) t ∂μ) ≤
      ∫ t, sᶜ.indicator (fun t => |B| * √(mass ν g t)) t ∂μ := by
  have e : pairAt ν u (cut s g) = s.indicator (pairAt ν u g) := by
    funext t
    by_cases ht : t ∈ s <;> simp [pairAt,cut,indicator,ht]
  obtain ⟨i,d⟩ := pairing h p
  rw [dist_eq_norm,e,← integral_sub i (i.indicator hs)]
  refine norm_integral_le_of_norm_le ((p.norm.const_mul _).indicator hs.compl) ?_
  filter_upwards [d] with t ht
  rw [Real.norm_eq_abs] at ht
  by_cases a : t ∈ s <;> simp [a,ht]

theorem L2Limit.mixed {U : ℕ → ℝ × X → ℝ} {v : ℝ × X → ℝ}
    (l : L2Limit μ ν U v) (h : ∀ i, Cap μ ν (U i) B) (b : Cap μ ν v B)
    (p : MixedTest μ ν g) :
    Tendsto (fun j => ∫ t, pairAt ν (U j) g t ∂μ) atTop (𝓝 (∫ t, pairAt ν v g t ∂μ)) := by
  let m := mass_meas p.meas
  let S (k : ℕ) := {t | m.mk (mass ν g) t ≤ (k:ℝ)^2}
  have s (k) : MeasurableSet (S k) :=
    measurableSet_le m.stronglyMeasurable_mk.measurable measurable_const
  have c (k) : Cap μ ν (cut (S k) g) k := by
    refine ⟨p.meas.indicator ((s k).preimage measurable_fst),?_,?_⟩
    · filter_upwards [p.slices] with t ht
      by_cases e : t ∈ S k
      · simpa [cut,e] using ht
      simp [cut,e]
    filter_upwards [m.ae_eq_mk] with t ht
    by_cases e : t ∈ S k
    · have q : mass ν g t ≤ (k:ℝ)^2 := ht.trans_le e
      simpa [mass,cut,e] using q
    simp [mass,cut,e]
  let F (t : ℝ) := |B| * √(mass ν g t)
  have j : Integrable F μ := p.norm.const_mul _
  have z : Tendsto (fun k => ∫ t, (S k)ᶜ.indicator F t ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence F
      (fun k => (j.indicator (s k).compl).aestronglyMeasurable) j ?_ ?_
    · intro k
      refine ae_of_all _ fun t => ?_
      have fp : 0 ≤ F t := by unfold F; positivity
      by_cases e : t ∈ S k <;> simp [e,fp,Real.norm_of_nonneg fp]
    refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (√(m.mk (mass ν g) t)))] with k hk
    have e : t ∈ S k := (Real.sqrt_le_iff.mp hk).2
    simp [e]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := (z.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (l _ (c k).l2) (ε/3) (by positivity)] with i hi
  have x := (cut_error (h i) p _ (s k)).trans_lt hk
  have y := (cut_error b p _ (s k)).trans_lt hk
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add x ((dist_triangle _ _ _).trans_lt
      (add_lt_add hi ((dist_comm _ _).trans_lt y)))).trans_eq (by ring))

end KacLandau.Hierarchy.Compactness
end
