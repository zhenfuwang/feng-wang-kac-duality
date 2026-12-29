import KacLandau.Approx
import KacLandau.Density
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-! # Simultaneous limits of densities bounded in L² -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau

theorem hilbert_subnet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : ℕ → H} {C : ℝ} (h : ∀ m, ‖F m‖ ≤ C) :
    ∃ v : H, ∀ g : H, Tendsto (fun m => ⟪F m,g⟫) subnet (𝓝 ⟪v,g⟫) := by
  let A (x : H) := limUnder subnet (fun m => ⟪F m,x⟫)
  have b (x : H) (m : ℕ) : |⟪F m,x⟫| ≤ C * ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h m) (norm_nonneg _))
  have l (x : H) : Tendsto (fun m => ⟪F m,x⟫) subnet (𝓝 (A x)) := bounded_subnet (b x)
  let L : H →ₗ[ℝ] ℝ := {
    toFun := A
    map_add' x y := tendsto_nhds_unique (l _) (((l x).add (l y)).congr fun _ =>
      (inner_add_right _ _ _).symm)
    map_smul' c x := tendsto_nhds_unique (l _) (((l x).const_mul c).congr fun _ =>
      (real_inner_smul_right _ _ _).symm) }
  let R := L.mkContinuous C (fun x => (Real.norm_eq_abs _).le.trans
    (le_of_tendsto' (l x).abs (b x)))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm R,fun g => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  exact l g

variable {X : Type*} [MeasureSpace X] {C : ℝ}

theorem l2_prod {a b : X → ℝ} (ha : MemLp a 2) (hb : MemLp b 2) :
    ⟪ha.toLp a,hb.toLp b⟫ = ∫ x, a x * b x := by
  rw [L2.inner_def]
  exact integral_congr_ae ((ha.coeFn_toLp.and hb.coeFn_toLp).mono fun x h => by
    simp only [Real.inner_apply,h.1,h.2])

theorem PDF.in_l2 (p : PDF X) (cap : ∀ᵐ x, p x ≤ C) :
    MemLp p.val 2 ∧ ∫ x, p x ^ 2 ≤ C := by
  have i := p.int.const_mul C
  have h : ∀ᵐ x, p x ^ 2 ≤ C * p x := cap.mono fun x hx => by
    rw [sq]; exact mul_le_mul_of_nonneg_right hx (p.nonneg x)
  refine ⟨(memLp_two_iff_integrable_sq p.meas.aestronglyMeasurable).mpr
    (i.mono' (p.meas.pow_const 2).aestronglyMeasurable ?_),?_⟩
  · exact h.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg _)).le.trans hx
  · exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i h).trans_eq
      (by rw [integral_const_mul,p.mass,mul_one])

theorem PDF.weak_l2 (p : ℕ → PDF X) (cap : ∀ m, ∀ᵐ x, p m x ≤ C) :
    ∃ F : X → ℝ, Measurable F ∧ MemLp F 2 ∧ ∀ g : X → ℝ, MemLp g 2 →
      Tendsto (fun m => ∫ x, p m x * g x) subnet (𝓝 (∫ x, F x * g x)) := by
  have h (m) := (p m).in_l2 (cap m)
  let q (m : ℕ) := (h m).1.toLp (p m).val
  have b (m) : ‖q m‖ ≤ √C := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,l2_prod]
    simpa only [sq] using (h m).2
  obtain ⟨F,hF⟩ := hilbert_subnet b
  refine ⟨F,Lp.stronglyMeasurable F |>.measurable,Lp.memLp F,fun g hg => ?_⟩
  have l := hF (hg.toLp g)
  have e : ⟪F,hg.toLp g⟫ = ∫ x, F x * g x := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx])
  rw [e] at l
  exact l.congr fun m => l2_prod (h m).1 hg

private theorem proj_sign {x y : ℝ} (hy : y ∈ Icc 0 C) :
    (y - min C (max 0 x)) * (x - min C (max 0 x)) ≤ 0 := by
  have nc := hy.1.trans hy.2
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,min_eq_right nc,sub_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy.1 hx
  rw [max_eq_right hx]
  rcases le_total x C with t|t
  · simp [min_eq_right t]
  rw [min_eq_left t]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr t)

theorem PDF.weak_bounded (p : ℕ → PDF X) (hC : 0 ≤ C) (cap : ∀ m, ∀ᵐ x, p m x ≤ C) :
    ∃ F : X → ℝ, Measurable F ∧ MemLp F 2 ∧ (∀ x, F x ∈ Icc 0 C) ∧
      ∀ g : X → ℝ, MemLp g 2 →
      Tendsto (fun m => ∫ x, p m x * g x) subnet (𝓝 (∫ x, F x * g x)) := by
  obtain ⟨f,m,i,l⟩ := weak_l2 p cap
  let F (x : X) := min C (max 0 (f x))
  have b (x) : F x ∈ Icc 0 C := ⟨le_min hC (le_max_left _ _),min_le_left _ _⟩
  have j : Measurable F := measurable_const.min (measurable_const.max m)
  have k : MemLp F 2 := by
    apply i.mono j.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (b x).1]
    exact (min_le_right _ _).trans (max_le (abs_nonneg _) (le_abs_self _))
  have u := i.sub k
  have w : ∫ x, (f x - F x) ^ 2 ≤ 0 := by
    have z := (l _ u).sub_const (∫ x, F x * (f-F) x)
    erw [← integral_sub' (i.integrable_mul u) (k.integrable_mul u)] at z
    have e : (fun x => (f x - F x) ^ 2) = f * (f-F) - F * (f-F) := by
      funext x; simp only [Pi.sub_apply,Pi.mul_apply]; ring
    rw [e]
    apply le_of_tendsto' z
    intro n
    erw [← integral_sub (((p n).in_l2 (cap n)).1.integrable_mul u) (k.integrable_mul u)]
    refine integral_nonpos_of_ae ((cap n).mono fun x hx => ?_)
    simp only [Pi.sub_apply,Pi.mul_apply,← sub_mul]
    exact proj_sign ⟨(p n).nonneg x,hx⟩
  have e := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x - F x))
    ((memLp_two_iff_integrable_sq u.1).mp u)).mp (le_antisymm w
      (integral_nonneg fun x => sq_nonneg _))
  have eq : f =ᵐ[volume] F := e.mono fun x hx => sub_eq_zero.mp
    (sq_eq_zero_iff.mp (show (f x - F x)^2 = 0 from hx))
  refine ⟨F,j,k,b,fun g hg => ?_⟩
  rw [← integral_congr_ae (show (fun x => f x * g x) =ᵐ[volume] fun x => F x * g x from
    eq.mono fun x hx => congrArg (· * g x) hx)]
  exact l g hg

end KacLandau
end
