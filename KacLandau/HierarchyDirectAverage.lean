import KacLandau.HierarchyDirectKernel

/-! # Testing locally integrable coefficients with translated tensor kernels -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense
open ContinuousLinearMap
variable {μ : Measure (ℝ × Config n)} [SFinite μ] {U : ℝ × Config n → ℝ}
  {ψ k : Config n → ℝ}

def LocalMass (μ : Measure (ℝ × Config n)) (U : ℝ × Config n → ℝ) :=
  ∀ C : Set (Config n), IsCompact C → ∃ H : ℝ × Config n → ℝ,
    Integrable H μ ∧ ∀ z, z.2 ∈ C → H z = U z

def applyTest (μ : Measure (ℝ × Config n)) (U : ℝ × Config n → ℝ)
    (ψ : Config n → ℝ) := ∫ z, U z * ψ z.2 ∂μ

omit [SFinite μ] in
theorem LocalMass.int (p : LocalMass μ U) (d : Continuous ψ) (c : HasCompactSupport ψ) :
    Integrable (fun z => U z * ψ z.2) μ := by
  obtain ⟨H,i,b⟩ := p _ c.isCompact
  obtain ⟨C,h⟩ := c.exists_bound_of_continuous d
  refine (i.mul_bdd (d.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun z => h z.2)).congr (ae_of_all _ fun z => ?_)
  by_cases e : z.2 ∈ tsupport ψ
  · simp [b z e]
  simp [image_eq_zero_of_notMem_tsupport e]

theorem transpose (p : LocalMass μ U) (d : Continuous ψ) (c : HasCompactSupport ψ)
    (s : Continuous k) (b : HasCompactSupport k) :
    let F := fun y => ψ y * applyTest μ U (fun x => k (x-y))
    Integrable F ∧ (∫ y, F y) = applyTest μ U (ψ ⋆[mul ℝ ℝ] k) := by
  let f (y : Config n) (z : ℝ × Config n) := ψ y * (U z * k (z.2-y))
  obtain ⟨H,i,e⟩ := p _ ((c.isCompact.prod b.isCompact).image
    (continuous_fst.add continuous_snd))
  obtain ⟨C,h⟩ := b.exists_bound_of_continuous s
  have v : Integrable (Function.uncurry f) (volume.prod μ) := by
    have a : Continuous (fun q : Config n × (ℝ × Config n) => k (q.2.2-q.1)) :=
      s.comp (continuous_snd.snd.sub continuous_fst)
    refine (((d.integrable_of_hasCompactSupport c).mul_prod i).mul_bdd a.aestronglyMeasurable
      (ae_of_all _ fun q => h (q.2.2-q.1))).congr (ae_of_all _ fun ⟨y,z⟩ => ?_)
    simp only [Function.uncurry,f,mul_assoc]
    by_cases o : y ∈ tsupport ψ
    · by_cases t : z.2-y ∈ tsupport k
      · rw [e z ⟨(y,z.2-y),⟨o,t⟩,by simp⟩]
      simp [image_eq_zero_of_notMem_tsupport t]
    simp [image_eq_zero_of_notMem_tsupport o]
  simp only [applyTest,← integral_const_mul]
  refine ⟨v.integral_prod_left, (integral_integral_swap v).trans ?_⟩
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [convolution_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by unfold f; ring)

theorem comm (ψ k : Config n → ℝ) :
    ψ ⋆[mul ℝ ℝ] k = k ⋆[mul ℝ ℝ] ψ := by
  have : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
    (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
    (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩
  rw [← convolution_flip]
  funext x
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

omit [SFinite μ] in
theorem approx (p : LocalMass μ U) (d : Continuous ψ) (c : HasCompactSupport ψ) :
    Tendsto (fun m => applyTest μ U (K m ⋆[mul ℝ ℝ] ψ)) atTop (𝓝 (applyTest μ U ψ)) := by
  obtain ⟨C,h⟩ := c.exists_bound_of_continuous d
  obtain ⟨H,i,e⟩ := p _ (((isCompact_closedBall (0 : Config n) 1).prod c.isCompact).image
    (continuous_fst.add continuous_snd))
  have cp := (norm_nonneg _).trans (h 0)
  refine tendsto_integral_of_dominated_convergence (fun z => ‖H z‖ * C)
    (fun m => (p.int (c.continuous_convolution_right (mul ℝ ℝ)
      (pdf m n).int.locallyIntegrable d) ((compact m).convolution _ c)).aestronglyMeasurable)
    (i.norm.mul_const _) (fun m => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (pt d z.2).const_mul _)
  rw [convolution_mul]
  by_cases l : H z = U z
  · rw [l,norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
    have j : Integrable (fun x => K m x * ψ (z.2 - x)) :=
      c.convolutionExists_right (mul ℝ ℝ) (pdf m n).int.locallyIntegrable d z.2
    refine (integral_mono j.norm ((pdf m n).int.mul_const C) (fun x => ?_)).trans_eq
      (by rw [integral_mul_const,(pdf m n).mass,one_mul])
    rw [norm_mul,Real.norm_of_nonneg ((pdf m n).nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _) ((pdf m n).nonneg _)
  have y (x : Config n) : K m x * ψ (z.2-x) = 0 := by
    by_contra r
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp r
    have h : ‖x‖ ≤ 1 := (supported m a).trans (by simp [radius,inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg m : (0:ℝ) ≤ m))])
    exact l (e z ⟨(x,z.2-x),⟨by simpa using h,subset_tsupport _ b⟩,by simp⟩)
  simp only [y,integral_zero,mul_zero,norm_zero]
  exact mul_nonneg (norm_nonneg _) cp

end Dense

end KacLandau.Hierarchy.Exchange.Physical
end
