import KacLandau.HierarchyChargeCylinder

/-! # Bounded smooth extensions of scalar velocity coefficients

An entry is interpolated with a constant by a compactly supported
velocity bump. Only the bounds on that bump's support are used.
Measurability of derivatives is obtained from difference quotients.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange.PhysicalExt
open Bridge Bridge.Moll

variable {n : ℕ} {U : ℝ → Config n → ℝ} {α : ℝ → Velocity → ℝ}

theorem measurable_partial (d : ∀ t, ContDiff ℝ 1 (U t))
    (m : Measurable (Function.uncurry U)) (v : Config n) :
    Measurable (partialAt v U) := by
  let δ (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have j : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show 0 < (1 : ℝ) / (k + 1 : ℝ) by positivity⟩
  let D (k : ℕ) (z : ℝ × Config n) :=
    (δ k)⁻¹ * (U z.1 (z.2 + δ k • v) - U z.1 z.2)
  have a (k : ℕ) : Measurable (D k) :=
    measurable_const.mul ((m.comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub m)
  refine measurable_of_tendsto_metrizable a (tendsto_pi_nhds.mpr fun z => ?_)
  let f (r : ℝ) := z.2 + r • v
  have e : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z.2
  have h := ((d z.1).differentiable one_ne_zero (f 0)).hasFDerivAt.comp_hasDerivAt 0 e
  simpa only [Function.comp_def,f,zero_smul,add_zero,zero_add,smul_eq_mul,D,partialAt,dir] using
    h.tendsto_slope_zero_right.comp j

structure RegularEntry (U : ℝ → Config n → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ 1 (U t)
  joint : Measurable (Function.uncurry U)
  bound : ∃ M : ℝ, ∀ z, ‖Function.uncurry U z‖ ≤ M
  lipschitz : ∃ C : ℝ≥0, ∀ t, LipschitzWith C (U t)

theorem RegularEntry.coefficient (e : RegularEntry U) (v : Config n) : Coefficient v U := by
  refine ⟨e.smooth,e.joint,measurable_partial e.smooth e.joint v,e.bound,?_⟩
  obtain ⟨C,b⟩ := e.lipschitz
  refine ⟨C * ‖v‖,fun z => ?_⟩
  exact ((fderiv ℝ (U z.1) z.2).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (b _)) (norm_nonneg _))

theorem regular_zero : RegularEntry (fun _ (_ : Config n) => (0:ℝ)) := by
  refine ⟨fun _ => contDiff_const,measurable_const,⟨0,fun _ => ?_⟩,
    ⟨0,fun _ => LipschitzWith.const _⟩⟩
  exact norm_zero.le

def blend (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (α : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) := c + θ x * (α t x - c)

theorem blend_smooth (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (d : ∀ t, ContDiff ℝ 1 (α t)) (t : ℝ) : ContDiff ℝ 1 (blend θ c α t) :=
  contDiff_const.add (θ.contDiff.mul ((d t).sub contDiff_const))

theorem blend_joint (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (m : Measurable (Function.uncurry α)) : Measurable (Function.uncurry (blend θ c α)) :=
  measurable_const.add ((θ.continuous.measurable.comp measurable_snd).mul (m.sub measurable_const))

theorem blend_deriv (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (d : ∀ t, ContDiff ℝ 1 (α t)) (t : ℝ) (x : Velocity) :
    fderiv ℝ (blend θ c α t) x =
      θ x • fderiv ℝ (α t) x + (α t x - c) • fderiv ℝ (θ : Velocity → ℝ) x := by
  have q : DifferentiableAt ℝ (fun y => α t y - c) x :=
    ((d t).differentiable one_ne_zero x).sub_const _
  have p := (show ContDiff ℝ 1 (θ : Velocity → ℝ) from θ.contDiff).differentiable one_ne_zero x
  have k := (p.hasFDerivAt.mul q.hasFDerivAt).const_add c
  have h : fderiv ℝ (fun y => α t y - c) x = fderiv ℝ (α t) x :=
    (((d t).differentiable one_ne_zero x).hasFDerivAt.sub_const c).fderiv
  rw [h] at k
  exact k.fderiv


theorem blend_bound (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (d : ∀ t, ContDiff ℝ 1 (α t))
    (l : ∃ K : ℝ, ∀ t, ∀ x ∈ closedBall 0 θ.rOut, ‖α t x‖ ≤ K ∧ ‖fderiv ℝ (α t) x‖ ≤ K) :
    ∃ K L : ℝ, 0 ≤ L ∧ ∀ t x,
      ‖blend θ c α t x‖ ≤ K ∧ ‖fderiv ℝ (blend θ c α t) x‖ ≤ L := by
  obtain ⟨K,k⟩ := l
  have p : ContDiff ℝ 1 (θ : Velocity → ℝ) := θ.contDiff
  obtain ⟨R,r⟩ := (θ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (p.continuous_fderiv one_ne_zero)
  have nn : 0 ≤ K :=
    (norm_nonneg _).trans (k 0 0 (mem_closedBall_self θ.rOut_pos.le)).1
  have nr : 0 ≤ R := (norm_nonneg _).trans (r 0)
  refine ⟨‖c‖ + (K + ‖c‖),K + (K + ‖c‖) * R,by positivity,fun t x => ?_⟩
  have a : ‖θ x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg θ.nonneg]; exact θ.le_one
  by_cases hx : x ∈ closedBall 0 θ.rOut
  · obtain ⟨v,w⟩ := k t x hx
    have s := (norm_sub_le (α t x) c).trans (add_le_add_left v ‖c‖)
    constructor
    · apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) a).trans s)
    rw [blend_deriv θ c d]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) a).trans w)
      (mul_le_mul s (r x) (norm_nonneg _) (by positivity))
  have z : (θ : Velocity → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (by rwa [θ.tsupport_eq])
  have e : blend θ c α t =ᶠ[𝓝 x] Function.const _ c := by
    filter_upwards [z] with y hy
    simp [blend,hy]
  rw [e.eq_of_nhds,e.fderiv_eq (𝕜 := ℝ),fderiv_const,Pi.zero_apply,norm_zero]
  exact ⟨le_add_of_nonneg_right (by positivity),by positivity⟩

set_option maxHeartbeats 600000 in
theorem regular_slot (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (d : ∀ t, ContDiff ℝ 1 (α t)) (m : Measurable (Function.uncurry α))
    (l : ∃ K : ℝ, ∀ t, ∀ x ∈ closedBall 0 θ.rOut, ‖α t x‖ ≤ K ∧ ‖fderiv ℝ (α t) x‖ ≤ K)
    (i : Fin n) : RegularEntry (fun t x => blend θ c α t (x i)) := by
  have pr : LipschitzWith 1 (fun x : Config n => x i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    exact norm_le_pi_norm (x-y) i
  have b := blend_smooth θ c d
  have a := blend_joint θ c m
  obtain ⟨K,L,nl,h⟩ := blend_bound θ c d l
  let C : ℝ≥0 := ⟨L,nl⟩
  have me : Measurable (fun z : ℝ × Config n => z.2 i) := by fun_prop
  refine ⟨fun t => (b t).comp (contDiff_apply ℝ Velocity i),
    a.comp (measurable_fst.prodMk me),
    ⟨K,fun z => (h z.1 (z.2 i)).1⟩,⟨C * 1,fun t => ?_⟩⟩
  have j : LipschitzWith C (blend θ c α t) :=
    lipschitzWith_of_nnnorm_fderiv_le ((b t).differentiable one_ne_zero) fun x => (h t x).2
  exact j.comp pr

theorem regular_blend (α : ℝ → Velocity → ℝ) (θ : ContDiffBump (0 : Velocity)) (c : ℝ)
    (l : (∀ t, ContDiff ℝ 1 (α t)) ∧ Measurable (Function.uncurry α) ∧
      ∃ K : ℝ, ∀ t, ∀ x ∈ closedBall 0 θ.rOut, ‖α t x‖ ≤ K ∧ ‖fderiv ℝ (α t) x‖ ≤ K)
    (i : Fin n) : RegularEntry (fun t x => blend θ c α t (x i)) :=
  regular_slot θ c l.1 l.2.1 l.2.2 i

end KacLandau.Hierarchy.Exchange.PhysicalExt
end
