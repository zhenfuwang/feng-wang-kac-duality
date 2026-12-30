import KacLandau.SDEJointLimit

/-! # Continuous versions on a closed graph of stochastic integrals -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MartingaleSystem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Terminal

variable {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ≥0 → E →L[ℝ] Lp ℝ 2 μ} {x : E} {z : Lp ℝ 2 μ}
    {ι : Type*} {H : ι → E} {K : ι → Lp ℝ 2 μ}

def Approx (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (U : ℝ≥0 → E →L[ℝ] Lp ℝ 2 μ)
    (x : E) (z : Lp ℝ 2 μ) : Prop :=
  ∃ Y, Represents F Y z ∧ ∀ t, Y t =ᵐ[μ] (U t x : Ω → ℝ)

theorem span_approx (h : ∀ i, Approx F U (H i) (K i)) {q : E × Lp ℝ 2 μ}
    (hq : q ∈ Submodule.span ℝ (range (fun i => (H i,K i)))) :
    Approx F U q.1 q.2 := by
  induction hq using Submodule.span_induction with
  | mem q hq => obtain ⟨i,rfl⟩ := hq; exact h i
  | zero =>
    refine ⟨0,⟨fun _ => measurable_const,Eventually.of_forall fun _ => continuous_const,
      fun _ => integrable_zero _ _ _,?_⟩,fun t => ?_⟩
    · intro t B _
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ).symm)
    · rw [Prod.fst_zero,map_zero]
      exact (Lp.coeFn_zero ℝ 2 μ).symm
  | add p q _ _ hp hq =>
    obtain ⟨Y,r,e⟩ := hp
    obtain ⟨V,g,a⟩ := hq
    refine ⟨Y+V,r.add g,fun t => ?_⟩
    rw [Prod.fst_add,map_add]
    exact ((e t).add (a t)).trans (Lp.coeFn_add _ _).symm
  | smul c p _ hp =>
    obtain ⟨Y,r,e⟩ := hp
    refine ⟨c • Y,r.smul c,fun t => ?_⟩
    rw [Prod.smul_fst,map_smul]
    exact ((e t).const_smul c).trans (Lp.coeFn_smul _ _).symm

def ContinuousVersion (μ : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ V : ℝ≥0 → Ω → ℝ, (∀ᵐ q ∂μ, Continuous (fun t => V t q)) ∧ ∀ t, V t =ᵐ[μ] Y t

theorem set_limit {B : Set Ω} (b : MeasurableSet B) {z : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ}
    (l : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun k => ∫ q in B, z k q ∂μ) atTop (𝓝 (∫ q in B, w q ∂μ)) := by
  have e (a : Lp ℝ 2 μ) : (∫ q in B, a q ∂μ) = ⟪Lp.const 2 μ (1:ℝ),cut b a⟫ := by
    rw [inner_one,integral_congr_ae (cut_ae _ _),integral_indicator b]
  simp only [e]
  exact tendsto_const_nhds.inner ((cut b).continuous.continuousAt.tendsto.comp l)

theorem graph_limit (h : ∀ i, Approx F U (H i) (K i))
    (g : (x,z) ∈ (Submodule.span ℝ (range (fun i => (H i,K i)))).topologicalClosure) :
    ContinuousVersion μ (fun t => U t x) ∧
    ∀ t, AEStronglyMeasurable[F t] (U t x) μ ∧
      ∀ {B : Set Ω}, MeasurableSet[F t] B → (∫ q in B, U t x q ∂μ) = ∫ q in B, z q ∂μ := by
  let S := Submodule.span ℝ (range (fun i => (H i,K i)))
  change (x,z) ∈ closure (S : Set _) at g
  choose p a d using fun k => Metric.mem_closure_iff.mp g ((rate k)^2) (by unfold rate; positivity)
  have l : Tendsto p atTop (𝓝 (x,z)) := by
    have r : Tendsto rate atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have r' := r.pow 2
    rw [zero_pow (by decide : 2 ≠ (0 : ℕ))] at r'
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r'
        (fun _ => dist_nonneg) (fun k => (dist_comm _ _).le.trans (d k).le))
  have e (k) : dist z (p k).2 ≤ (rate k)^2 :=
    by
      have v := d k
      rw [Prod.dist_eq] at v
      exact (le_max_right _ _).trans v.le
  have r (k) : ‖(p (k+1)).2 - (p k).2‖ ≤ 2*(rate k)^2 := by
    rw [← dist_eq_norm]
    refine (dist_triangle _ z _).trans ?_
    rw [dist_comm _ z]
    refine (add_le_add (e _) (e _)).trans ?_
    unfold rate
    rw [pow_succ (1/2:ℝ) k]
    nlinarith [sq_nonneg ((1/2:ℝ)^k)]
  choose Y y w using fun k => span_approx h (a k)
  obtain ⟨V,v⟩ := path_limit y r
  have u (t) : Tendsto (fun k => U t (p k).1) atTop (𝓝 (U t x)) :=
    ((U t).continuous.tendsto _).comp l.fst_nhds
  constructor
  · refine ⟨V,v.mono fun _ a => a.1,fun t => ?_⟩
    obtain ⟨m,hm,j⟩ := (tendstoInMeasure_of_tendsto_Lp (u t)).exists_seq_tendsto_ae
    filter_upwards [v,j,ae_all_iff.mpr (fun k => w (m k) t)] with q f b c
    exact tendsto_nhds_unique (((f.2 t).comp hm.tendsto_atTop).congr'
      (Eventually.of_forall c)) b
  intro t
  constructor
  · exact (isClosed_aestronglyMeasurable (F.le t)).mem_of_tendsto (u t)
      (Eventually.of_forall fun k =>
        ((y k).adapted t).stronglyMeasurable.aestronglyMeasurable.congr (w k t))
  · intro B b
    refine tendsto_nhds_unique ((set_limit (F.le t _ b) (u t)).congr'
      (Eventually.of_forall fun k => ?_)) (set_limit (F.le t _ b) l.snd_nhds)
    exact (integral_congr_ae (ae_restrict_of_ae (w k t).symm)).trans ((y k).terminal t b)

end Terminal
end KacLandau.SDE.Driver
end
