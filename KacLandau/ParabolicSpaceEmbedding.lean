import KacLandau.ParabolicSpaceUniform

/-! # Continuous and smooth representatives from compact Sobolev bounds -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

def precise (u : Config n → ℝ) (x : Config n) :=
  limUnder atTop (fun m => mollify m u x)

theorem uniform (p : Order (degree n + 1) u) :
    TendstoUniformly (fun m => mollify m u) (precise u) atTop := by
  have b : UniformCauchySeqOn (fun m => mollify m u) atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    have y := (gap_uniform p).eventually (Metric.ball_mem_nhds (0:ℝ) he)
    obtain ⟨f,af,g,ag,l⟩ := eventually_prod_iff.mp y
    obtain ⟨j,h⟩ := eventually_atTop.1 af
    refine ⟨max j.1 j.2,fun r hr s hs x _ => ?_⟩
    have w := l (x := (r,s)) (h _ ⟨(le_max_left _ _).trans hr,(le_max_right _ _).trans hs⟩)
      (eventually_top.mp ag x)
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,gap,Pi.sub_apply] using w
  refine tendstoUniformlyOn_univ.mp (b.tendstoUniformlyOn_of_tendsto fun x hx => ?_)
  exact tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp (b.cauchy_map hx))

theorem precise_ae (p : Order (degree n + 1) u) : precise u =ᵐ[volume] u := by
  have z : TendstoInMeasure volume (fun m => mollify m u) atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun m => (int m p.loc.int).1) p.loc.int.1 ?_
    have y := ENNReal.tendsto_ofReal (Barrier.Entropy.Root.strong p.loc.int)
    rw [ENNReal.ofReal_zero] at y
    refine y.congr fun m => ?_
    rw [eLpNorm_one_eq_lintegral_enorm,lOne,
      ofReal_integral_eq_lintegral_ofReal ((int m p.loc.int).sub p.loc.int).abs
        (ae_of_all _ fun _ => abs_nonneg _)]
    simp [Real.enorm_eq_ofReal_abs]
  obtain ⟨σ,h,e⟩ := z.exists_seq_tendsto_ae
  exact e.mono fun x hx => tendsto_nhds_unique ((uniform p).tendsto_at x |>.comp h.tendsto_atTop) hx

theorem uniform_gradient (v : Index n → Config n → ℝ)
    (l : ∀ i, Order (degree n + 1) (v i)) (p : Localized u)
    (h : ∀ i, WeakDir (unit i) u (v i)) :
    TendstoUniformly (fun m => fderiv ℝ (mollify m u))
      (fun x => ∑ i, precise (v i) x • coord i) atTop := by
  have e (m : ℕ) (x : Config n) :
      fderiv ℝ (mollify m u) x = ∑ i, mollify m (v i) x • coord i := by
    ext y
    rw [first_expansion y,_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (h i).moll p,_root_.smul_apply,smul_eq_mul,mul_comm]
    rfl
  rw [tendstoUniformly_iff_tendsto,uniformity_eq_comap_nhds_zero,tendsto_comap_iff]
  have j (i) := uniform (l i)
  simp only [tendstoUniformly_iff_tendsto,uniformity_eq_comap_nhds_zero,
    tendsto_comap_iff,Function.comp_def] at j ⊢
  simp only [e,← Finset.sum_sub_distrib]
  have t := tendsto_finsetSum Finset.univ (fun i _ => (j i).smul_const (coord i))
  simp only [zero_smul,Finset.sum_const_zero] at t
  refine t.congr fun x => Finset.sum_congr rfl fun i _ => ?_
  exact sub_smul (mollify x.1 (v i) x.2) (precise (v i) x.2) (coord i)

theorem precise_smooth (k : ℕ) (p : Order (degree n + 1 + k) u) :
    ContDiff ℝ k (precise u) := by
  have l : Order (degree n + 1) u := by
    induction k with
    | zero => exact p
    | succ k ih => exact ih p.lower
  induction k generalizing u with
  | zero =>
    exact contDiff_zero.mpr ((uniform l).continuous
      (Eventually.of_forall fun m => (l.loc.moll m).smooth.continuous).frequently)
  | succ k ih =>
    choose v r y using p.next
    have e (i) : Order (degree n + 1) (v i) := by
      have t : ∀ j, ∀ w : Config n → ℝ, Order (degree n + 1 + j) w → Order (degree n + 1) w := by
        intro j
        induction j with
        | zero => exact fun _ h => h
        | succ j h => exact fun _ z => h _ z.lower
      exact t _ _ (r i)
    have d := hasFDerivAt_of_tendstoUniformly (uniform_gradient v e p.loc y)
      (fun m x => ((p.loc.moll m).diff x).hasFDerivAt) (fun x => (uniform l).tendsto_at x)
    refine (contDiff_succ_iff_fderiv (n := k)).mpr ⟨fun x => (d x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (precise u) = _ from funext fun x => (d x).fderiv]
    exact ContDiff.sum fun i _ => (ih (r i) (e i)).smul contDiff_const

end KacLandau.Parabolic.Interior
end
