import KacLandau.HierarchyPatchLimit

/-! # Terminal pairings against the moving product law

The Hellinger distance of probability densities is controlled by their
L¹ difference. This replaces the terminal square-root weight by the
current one for every fixed bounded measurable spatial test.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness
variable {T B : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}
    {v : Levels} {ψ : Config n → ℝ}

private theorem sqrt_gap {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) :
    (√a - √b)^2 ≤ |a - b| := by
  have r := Real.sq_sqrt pa
  have s := Real.sq_sqrt pb
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [r,s,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [r,s,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

theorem bounded_lift_cont (h : Regular f a) (p : 0 < T) (d : ∀ x, ‖ψ x‖ ≤ B) :
    Tendsto (fun t => ∫ x, (√((f t).tensor n x) * ψ x - √((f T).tensor n x) * ψ x)^2)
      (terminalFilter T) (𝓝 0) := by
  have l := (tensor_cont h.cont n T p.le).mul_const (B^2)
  rw [zero_mul] at l
  have m : terminalFilter T ≤ 𝓝[Ici (0:ℝ)] T := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds p)]
    exact le_trans inf_le_left nhdsWithin_le_nhds
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun t => ?_)
    (l.mono_left m)
  have i := ((((f t).tensor n).int.sub ((f T).tensor n).int).abs.mul_const (B^2))
  rw [lOne,← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i (ae_of_all _ fun x => ?_)
  simp only [← sub_mul,mul_pow]
  have b : ψ x ^ 2 ≤ B^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (d x) 2
  exact mul_le_mul (sqrt_gap (((f t).tensor n).nonneg x) (((f T).tensor n).nonneg x)) b
    (sq_nonneg _) (abs_nonneg _)

theorem ProductTraces.test_pair (e : ProductTraces f T v n)
    (h : Regular f a) (p : 0 < T) (b : bounded f T v)
    (m : Measurable ψ) (d : ∀ x, ‖ψ x‖ ≤ B) :
    Tendsto (testPair f v n ψ) (terminalFilter T) (𝓝 0) := by
  obtain ⟨C,j⟩ := spatialLift_bound b p n
  let G (t : ℝ) (x : Config n) := √((f t).tensor n x) * ψ x
  have i (t) : MemLp (G t) 2 := lift_slice f (fun _ => ψ) t m
    (MemLp.of_bound m.aestronglyMeasurable B (ae_of_all _ d))
  have lim := e.fixed_test h p b (i T)
    (ae_of_all _ fun x hx => by simp only [G,hx,Real.sqrt_zero,zero_mul])
  have z : Tendsto (fun t => ∫ x, spatialLift f v n t x * (G t x - G T x))
      (terminalFilter T) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have q := (bounded_lift_cont h p d).sqrt.const_mul |C|
    rw [Real.sqrt_zero,mul_zero] at q
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [j] with t ht
    have k := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := spatialLift f v n t) (g := G t - G T) (μ := volume)
      (by simpa only [ENNReal.ofReal_ofNat] using ht.1)
      (by simpa only [ENNReal.ofReal_ofNat] using (i t).sub (i T))
    have a := Real.sqrt_le_sqrt ht.2
    rw [Real.sqrt_sq_eq_abs] at a
    refine (norm_integral_le_integral_norm _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)))
    simpa only [norm_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,
      Pi.sub_apply,G] using k
  have r := z.add lim
  rw [add_zero] at r
  refine r.congr' ?_
  filter_upwards [j] with t ht
  simp_rw [mul_sub]
  erw [integral_sub (ht.1.integrable_mul (i t)) (ht.1.integrable_mul (i T)),sub_add_cancel]
  exact (congrFun (lift_pair f (v n) (fun _ => ψ)) t).symm

end KacLandau.Hierarchy.Bridge
end
