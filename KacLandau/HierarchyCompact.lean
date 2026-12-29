import KacLandau.WeakLimit
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A simultaneous weakly convergent subsequence

First take the same ultrafilter limit in each Hilbert space. A countable
array of scalar products against the original sequence determines that
limit on its closed span. Extract a strictly increasing sequence for this
array, then test arbitrary vectors by uniqueness of weak cluster points.
No separability hypothesis on the ambient spaces is needed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Compactness

theorem simultaneous {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℝ (H n)] [∀ n, CompleteSpace (H n)]
    (u : ∀ n, ℕ → H n) {B : ℝ} (b : ∀ n j, ‖u n j‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : ∀ n, H n), StrictMono φ ∧
      ∀ n (g : H n), Tendsto (fun j => ⟪u n (φ j),g⟫) atTop (𝓝 ⟪v n,g⟫) := by
  choose v hv using fun n => hilbert_subnet (b n)
  let U (j : ℕ) (p : ℕ × ℕ) := ⟪u p.1 j,u p.1 p.2⟫
  let V (p : ℕ × ℕ) := ⟪v p.1,u p.1 p.2⟫
  have t : Tendsto U subnet (𝓝 V) := tendsto_pi_nhds.mpr fun p => hv _ _
  obtain ⟨φ,m,d⟩ := subseq_tendsto_of_neBot
    (neBot_of_le (le_inf t (map_mono subnet_le) : map U subnet ≤ 𝓝 V ⊓ map U atTop))
  refine ⟨φ,v,m,fun n g => ?_⟩
  by_contra bad
  obtain ⟨s,hs,r⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,a⟩ := extraction_of_frequently_atTop r
  obtain ⟨w,l⟩ := hilbert_subnet (fun j => b n (φ (ψ j)))
  have f (i) : ⟪w,u n i⟫ = ⟪v n,u n i⟫ :=
    tendsto_nhds_unique (l _) (((tendsto_pi_nhds.mp d (n,i)).comp e.tendsto_atTop).mono_left
      subnet_le)
  have z (i) : ⟪u n i,w-v n⟫ = 0 := by
    rw [real_inner_comm,inner_sub_left,f,sub_self]
  have j : ⟪v n,w-v n⟫ = 0 :=
    tendsto_nhds_unique (hv n _) (tendsto_const_nhds.congr fun i => (z i).symm)
  have k : ⟪w,w-v n⟫ = 0 :=
    tendsto_nhds_unique (l _) (tendsto_const_nhds.congr fun i => (z _).symm)
  have qq : ⟪w-v n,w-v n⟫ = 0 := by rw [inner_sub_left,k,j,sub_self]
  have q : w = v n := sub_eq_zero.mp (inner_self_eq_zero.mp qq)
  subst w
  obtain ⟨i,hi⟩ := ((l g).eventually_mem hs).exists
  exact a i hi

variable {X : Type*} [MeasurableSpace X] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ν : Measure X} [SFinite ν] {u : ℝ × X → ℝ} {B : ℝ}

def mass (ν : Measure X) (u : ℝ × X → ℝ) (t : ℝ) := ∫ x, u (t,x)^2 ∂ν

def pairAt (ν : Measure X) (u g : ℝ × X → ℝ) (t : ℝ) :=
  ∫ x, u (t,x) * g (t,x) ∂ν

structure Cap (μ : Measure ℝ) (ν : Measure X) (u : ℝ × X → ℝ) (B : ℝ) : Prop where
  meas : AEStronglyMeasurable u (μ.prod ν)
  slices : ∀ᵐ t ∂μ, MemLp (fun x => u (t,x)) 2 ν
  bound : ∀ᵐ t ∂μ, mass ν u t ≤ B^2

omit [IsFiniteMeasure μ] in
theorem mass_meas (m : AEStronglyMeasurable u (μ.prod ν)) :
    AEStronglyMeasurable (mass ν u) μ :=
  (m.aemeasurable.pow_const 2).aestronglyMeasurable.integral_prod_right'

theorem Cap.l2 (h : Cap μ ν u B) : MemLp u 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq h.meas).mpr
  refine (integrable_prod_iff (h.meas.aemeasurable.pow_const 2).aestronglyMeasurable).mpr
    ⟨h.slices.mono fun _ ht => ht.integrable_sq,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (integrable_const _).mono_nonneg (mass_meas h.meas)
    (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) h.bound

theorem Cap.norm (h : Cap μ ν u B) :
    ‖h.l2.toLp u‖ ≤ √(∫ _t, B^2 ∂μ) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have i := h.l2.integrable_sq
  have e : (∫ z, ⟪h.l2.toLp u z,h.l2.toLp u z⟫ ∂μ.prod ν) =
      ∫ z, u z ^ 2 ∂μ.prod ν := integral_congr_ae (h.l2.coeFn_toLp.mono fun z hz => by
        simp only [Real.inner_apply,hz,sq])
  rw [e,integral_prod _ i]
  exact integral_mono_ae i.integral_prod_left (integrable_const _) h.bound

variable {U : ℕ → ℝ × X → ℝ} {v : ℝ × X → ℝ}

theorem slices_l2 (i : MemLp v 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x => v (t,x)) 2 ν := by
  filter_upwards [i.integrable_sq.prod_right_ae,i.aestronglyMeasurable.prodMk_left] with t j m
  exact (memLp_two_iff_integrable_sq m).mpr j

def L2Limit (μ : Measure ℝ) (ν : Measure X) (U : ℕ → ℝ × X → ℝ) (v : ℝ × X → ℝ) : Prop :=
  ∀ g : ℝ × X → ℝ, MemLp g 2 (μ.prod ν) →
    Tendsto (fun j => ∫ t, pairAt ν (U j) g t ∂μ) atTop (𝓝 (∫ t, pairAt ν v g t ∂μ))

theorem limit_cap (h : ∀ j, Cap μ ν (U j) B) (i : MemLp v 2 (μ.prod ν))
    (l : L2Limit μ ν U v) : Cap μ ν v B := by
  refine ⟨i.aestronglyMeasurable,slices_l2 i,?_⟩
  have k : Integrable (mass ν v) μ := i.integrable_sq.integral_prod_left
  apply ae_le_of_forall_setIntegral_le k (integrable_const _)
  intro s hs _
  let g := (Prod.fst ⁻¹' s).indicator v
  have gi : MemLp g 2 (μ.prod ν) := i.indicator (hs.preimage measurable_fst)
  have eq (a : ℝ × X → ℝ) : (∫ t, pairAt ν a g t ∂μ) = ∫ t in s, pairAt ν a v t ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ s <;> simp [pairAt,g,indicator,ht]
  have d := l g gi
  simp_rw [eq] at d
  have e : pairAt ν v v = mass ν v := by funext t; simp only [pairAt,mass,sq]
  rw [e] at d
  have a : 2 * (∫ t in s, mass ν v t ∂μ) ≤
      (∫ _t in s, B^2 ∂μ) + ∫ t in s, mass ν v t ∂μ := by
    apply le_of_tendsto' (d.const_mul 2)
    intro j
    have b : Integrable (pairAt ν (U j) v) μ := ((h j).l2.integrable_mul i).integral_prod_left
    rw [← integral_const_mul,← integral_add (integrable_const _) k.integrableOn]
    refine integral_mono_ae (b.integrableOn.const_mul _)
      ((integrable_const _).add k.integrableOn) (ae_restrict_of_ae ?_)
    filter_upwards [(h j).slices,slices_l2 i,(h j).bound] with t u' v' bd
    refine le_trans ?_ (add_le_add_left bd (mass ν v t))
    simp only [pairAt,mass]
    have m : Integrable (fun x => U j (t,x)*v (t,x)) ν := u'.integrable_mul v'
    rw [← integral_const_mul,← integral_add u'.integrable_sq v'.integrable_sq]
    exact integral_mono (m.const_mul _) (u'.integrable_sq.add v'.integrable_sq) fun x => by
      nlinarith only [sq_nonneg (U j (t,x) - v (t,x))]
  linarith

theorem l2_pair {g : ℝ × X → ℝ} (hu : MemLp u 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    ⟪hu.toLp u,hg.toLp g⟫ = ∫ t, pairAt ν u g t ∂μ := by
  rw [L2.inner_def]
  have k : Integrable (fun z => u z * g z) (μ.prod ν) := hu.integrable_mul hg
  refine Eq.trans ?_ (integral_prod _ k)
  exact integral_congr_ae ((hu.coeFn_toLp.and hg.coeFn_toLp).mono fun z hz => by
    simp only [Real.inner_apply,hz.1,hz.2])

theorem compact_l2 {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (σ : ∀ n, Measure (Y n)) [∀ n, SFinite (σ n)]
    (w : ∀ n, ℕ → ℝ × Y n → ℝ) (h : ∀ n j, Cap μ (σ n) (w n j) B) :
    ∃ (φ : ℕ → ℕ) (z : ∀ n, ℝ × Y n → ℝ), StrictMono φ ∧ ∀ n,
      Measurable (z n) ∧ Cap μ (σ n) (z n) B ∧ L2Limit μ (σ n) (w n ∘ φ) (z n) := by
  let F (n j : ℕ) := (h n j).l2.toLp (w n j)
  obtain ⟨φ,z,m,d⟩ := simultaneous (H := fun n => Lp ℝ 2 (μ.prod (σ n))) F
    (fun n j => (h n j).norm)
  refine ⟨φ,fun n => z n,m, fun n => ?_⟩
  have p : L2Limit μ (σ n) (w n ∘ φ) (z n) := by
    intro g hg
    have k := d n (hg.toLp g)
    have e : ⟪z n,hg.toLp g⟫ = ∫ t, pairAt (σ n) (z n) g t ∂μ := by
      rw [L2.inner_def]
      have i : Integrable (fun y => z n y * g y) (μ.prod (σ n)) :=
        (Lp.memLp _).integrable_mul hg
      refine Eq.trans ?_ (integral_prod _ i)
      exact integral_congr_ae (hg.coeFn_toLp.mono fun y hy => by simp only [Real.inner_apply,hy])
    rw [e] at k
    exact k.congr fun j => l2_pair (h n (φ j)).l2 hg
  exact ⟨(Lp.stronglyMeasurable _).measurable,
    limit_cap (fun i => h n (φ i)) (Lp.memLp _) p,p⟩

end KacLandau.Hierarchy.Compactness
end
