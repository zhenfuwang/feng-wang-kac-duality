import KacLandau.EntropyBalanceMeasure

/-!
# The localized entropy identity

Only the entropy density and its time derivative are integrated directly
on compact cylinders. For the dissipation we first use spatial symmetry
on each time slice and then positivity and Tonelli's theorem. This avoids
a time-uniform bound on spatial derivatives.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε T t : ℝ} {χ : ℝ → ℝ} {F : ℝ → PDF (Config n)}

def entropyRate (γ ε : ℝ) (χ : ℝ → ℝ) (f : Config n → ℝ) (x : Config n) :=
  (1 + log (f x)) * regularized γ ε χ n f x

theorem loss_cont {f : Config n → ℝ} (d : ContDiff ℝ 2 f) (p : ∀ x, 0 < f x)
    (γ : ℝ) (he : 0 < ε) (c : Cut χ) : Continuous (loss γ ε χ f) := by
  have w := d.continuous_fderiv (by decide)
  refine Continuous.add (continuous_finsetSum _ fun l _ => ?_) (Continuous.const_mul ?_ _)
  · exact (((rate_cont γ he c.cont c.near l).mul
      ((w.clm_apply (firstV_cont l)).pow 2)).div d.continuous (fun x => (p x).ne'))
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ =>
    (w.clm_apply (continuous_const (y := Pi.single i (basis b)))).pow 2).div
    d.continuous (fun x => (p x).ne')

theorem cutoff_generator (γ ε : ℝ) (χ : ℝ → ℝ) (m : ℕ) :
    regularized γ ε χ n (cutoff m) = fun x => ε * laplacian (cutoff m) x := by
  funext x
  rw [regularized_cutoff]
  exact congrArg (ε * ·) (laplacian_rescale (shellCut_smooth 0) _ _).symm

theorem slice {u : ℝ × Config n → ℝ} (h : ContinuousOn u (Icc 0 T ×ˢ univ))
    (ht : t ∈ Icc 0 T) : Continuous (fun x => u (t,x)) :=
  h.comp_continuous (f := fun x => (t,x)) (by fun_prop) (fun x => ⟨ht,mem_univ _⟩)

namespace Flow

variable (a : Flow γ ε χ T F)
include a

theorem rate_continuous : ContinuousOn (fun z : ℝ × Config n =>
    entropyRate γ ε χ (F z.1).val z.2) (Icc 0 T ×ˢ univ) :=
  ((a.pde.cont.log (fun _ hz => (a.pos _ hz.1 _).ne')).const_add 1).mul a.rhs

theorem spatial (ht : t ∈ Ioc 0 T) (m : ℕ) :
    Integrable (fun x => cutoff m x * loss γ ε χ (F t).val x) ∧
    (∫ x, cutoff m x * loss γ ε χ (F t).val x) =
      (∫ x, regularized γ ε χ n (cutoff m) x * density (F t).val x) -
      ∫ x, cutoff m x * entropyRate γ ε χ (F t).val x := by
  have ht' := Ioc_subset_Icc_self ht
  have d := a.pde.smooth t ht
  have p := a.pos t ht'
  have i := ((cutoff_smooth m).continuous.mul
    (loss_cont d p γ a.heat_pos a.cut)).integrable_of_hasCompactSupport
      (cutoff_compact m).mul_right (μ := volume)
  have j := ((cutoff_smooth m).continuous.mul (slice a.rate_continuous ht')).integrable_of_hasCompactSupport
    (cutoff_compact m).mul_right (μ := volume)
  refine ⟨i,eq_sub_iff_add_eq.mpr ?_⟩
  rw [← regularized_symmetry (rate_cont γ a.heat_pos a.cut.cont a.cut.near)
    (cutoff_smooth m) (density_smooth d p) (cutoff_compact m),add_comm]
  refine (integral_add j i).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [Pi.mul_apply,regularized_density γ ε χ d p,mul_add,entropyRate])

theorem time_rate (ht : t ∈ Icc 0 T) (m : ℕ) :
    Integrable (fun z => cutoff m z.2 * entropyRate γ ε χ (F z.1).val z.2) (cylinder n t) ∧
    (∫ s in Ioc 0 t, ∫ x, cutoff m x * entropyRate γ ε χ (F s).val x) =
      (∫ x, cutoff m x * density (F t).val x) - ∫ x, cutoff m x * density (F 0).val x := by
  let D (s : ℝ) (x : Config n) := cutoff m x * entropyRate γ ε χ (F s).val x
  have i : Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 t)).prod volume) :=
    compact_int ht a.rate_continuous (cutoff_smooth m).continuous (cutoff_compact m)
  have k (s) (hs : s ∈ Icc 0 T) : Integrable (fun x => cutoff m x * density (F s).val x) :=
    ((cutoff_smooth m).continuous.mul (slice a.density_cont hs)).integrable_of_hasCompactSupport
      (cutoff_compact m).mul_right
  refine ⟨i,?_⟩
  rw [integral_integral_swap i,← integral_sub (k t ht) (k 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have w : MapsTo (fun s : ℝ => (s,x)) (Icc 0 t) (Icc 0 T ×ˢ univ) :=
    fun _ hs => ⟨Icc_subset_Icc_right ht.2 hs,mem_univ _⟩
  have d : ContinuousOn (fun s => D s x) (Icc 0 t) :=
    (a.rate_continuous.comp' (by fun_prop) w).const_mul _
  have v : ContinuousOn (fun s => cutoff m x * density (F s).val x) (Icc 0 t) :=
    (a.density_cont.comp' (by fun_prop) w).const_mul _
  dsimp only
  rw [← intervalIntegral.integral_of_le ht.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 v
    (fun s hs => ?_) (d.intervalIntegrable_of_Icc ht.1)
  exact (entropy_deriv (a.pde.equation s ⟨hs.1,hs.2.le.trans ht.2⟩ x)
    (a.pos s ⟨hs.1.le,hs.2.le.trans ht.2⟩ x)).const_mul _

theorem localized (ht : t ∈ Icc 0 T) (m : ℕ) :
    Integrable (fun z => cutoff m z.2 * loss γ ε χ (F z.1).val z.2) (cylinder n t) ∧
    (∫ z, cutoff m z.2 * loss γ ε χ (F z.1).val z.2 ∂cylinder n t) =
      (∫ s in Ioc 0 t, ∫ x, regularized γ ε χ n (cutoff m) x * density (F s).val x) -
      ((∫ x, cutoff m x * density (F t).val x) - ∫ x, cutoff m x * density (F 0).val x) := by
  obtain ⟨i,q⟩ := a.time_rate ht m
  have j : Integrable (fun z => regularized γ ε χ n (cutoff m) z.2 * density (F z.1).val z.2)
      (cylinder n t) := by
    rw [cutoff_generator]
    exact compact_int ht a.density_cont ((laplacian_cont (cutoff_smooth m)).const_mul ε)
      (laplacian_compact (cutoff_compact m)).mul_left
  unfold cylinder at i j ⊢
  let L (z : ℝ × Config n) := cutoff m z.2 * loss γ ε χ (F z.1).val z.2
  have mL : AEStronglyMeasurable L ((volume.restrict (Ioc 0 t)).prod volume) :=
    ((cutoff_smooth m).continuous.comp continuous_snd).aestronglyMeasurable.mul (a.loss_meas ht)
  have k : Integrable L ((volume.restrict (Ioc 0 t)).prod volume) := by
    refine (integrable_prod_iff mL).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (a.spatial ⟨hs.1,hs.2.trans ht.2⟩ m).1
    apply (j.integral_prod_left.sub i.integral_prod_left).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    refine (a.spatial ⟨hs.1,hs.2.trans ht.2⟩ m).2.symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (mul_nonneg (show 0 ≤ cutoff m x from shellCut_nn _ _)
        (loss_nn a.cut γ a.heat_pos ((F s).nonneg x)))).symm)
  refine ⟨k,?_⟩
  rw [integral_prod _ k,← q,← integral_sub j.integral_prod_left i.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (a.spatial ⟨hs.1,hs.2.trans ht.2⟩ m).2

end Flow
end KacLandau.Barrier.Entropy
end
