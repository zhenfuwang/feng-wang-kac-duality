import KacLandau.HierarchyChargeFlux

/-! # A single integrable majorant for all cutoff scales -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

def Small (T : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∃ W : ℝ → ℝ, IntegrableOn W (Ioc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ k, |F k t| ≤ √(radius k) * W t

theorem small_sum {ι : Type} [Fintype ι] {G : ι → ℕ → ℝ → ℝ}
    (h : ∀ i, Small T (G i)) : Small T (fun k t => ∑ i, G i k t) := by
  unfold Small at h
  choose W m q using h
  refine ⟨fun t => ∑ i, W i t,integrable_finsetSum _ (fun i _ => m i),?_⟩
  filter_upwards [ae_all_iff.mpr q] with t ht k
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ht i k)

theorem small_component (h : Horizon γ T M L f a) (tp : 0 < T)
    (info : FiniteFisher γ (f 0)) (sp : Rows.Spatial f T v)
    (cap : ∀ n, Cap (times T) volume (lift f (v n)) A) (i : Fin n) (j l : Axis) :
    Small T (fun k t => ∫ x, shellTerm γ k i j l (f t) (v n t) x ∂law n (f t).prob) := by
  obtain ⟨C,c,e⟩ := rescaled (axis i j) (axis i l)
  let Y (t : ℝ) := ∫ x, drag γ (f t) l x ^ 2 ∂(f t).prob
  have b := drag_integrable h tp info l
  have u : IntegrableOn Y (Ioc 0 T) := by
    simp only [Y,PDF.expect]
    exact b.integral_prod_left
  let D := 2 * KacLandau.budget M L * C
  have m : IntegrableOn (fun _ => A^2 + L) (Ioc (0:ℝ) T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨fun t => D * (A^2 + L + Y t),((m.integrable.fun_add u).const_mul D),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,b.prod_right_ae,cap_bound cap n,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp n)] with t ht gt ct it k
  have s := h.slice (Ioc_subset_Icc_self ht)
  have d : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_two s.budget_pos.le) c
  have q : 2 * (γ+2) ≤ momentOrder γ := (by linarith [s.hi] : 2 * (γ+2) ≤ 6).trans (momentOrder_ge _)
  have o := s.lower_int q
  have r : Integrable (fun x => drag γ (f t) l x ^ 2) (f t).prob := (f t).expect_int.mpr gt
  have z := mp_eval (f t).prob i
  have w := z.integrable_comp_of_integrable o
  have y := z.integrable_comp_of_integrable r
  have a' := it.integrable_sq.fun_add w
  have p := a'.fun_add y
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (p.const_mul (√(radius k)*D))
    (ae_of_all _ (boundary_point s (h.ref.profile ht.1) i j l c e _))).trans ?_)
  rw [integral_const_mul,integral_add a' y,integral_add it.integrable_sq w,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ct.2 ((mp_int z o).trans_le (s.lower_le q))) (mp_int z r).le) d) (Real.sqrt_nonneg _)

theorem boundary_small (h : SmoothSolution γ M f a) (tp : 0 < T)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0))
    (sp : Rows.Spatial f T v) (cap : ∀ n, Cap (times T) volume (lift f (v n)) A) (n : ℕ) :
    Small T (fun k t => boundary γ k (f t) (v n t)) := by
  obtain ⟨U,W,r⟩ := (h.reference mom).horizon mom T
  unfold boundary
  apply small_sum
  intro i
  apply small_sum
  intro j
  apply small_sum
  exact fun l => small_component r tp info sp cap i j l

end KacLandau.Hierarchy.Exchange
end
