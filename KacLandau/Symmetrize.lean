import KacLandau.PairAverage
import KacLandau.Signs

/-!
# Symmetrization of a doubly centered kernel

An independent copy of each variable lets us replace the kernel by a
four-point difference. Interchanging the two copies at any coordinate inserts
a Rademacher sign at precisely that coordinate. The energy is invariant.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {n : ℕ} {V : X × X → ℝ}

/-- Pointwise symmetry and cancellation in one variable imply cancellation
in the other as well. On the collision diagonal we always omit the term. -/
structure Centered (μ : Measure X) (V : X × X → ℝ) : Prop where
  symm : ∀ x y, V (x,y) = V (y,x)
  int : Integrable V (μ.prod μ)
  int₂ : Integrable (fun z => (V z)^2) (μ.prod μ)
  mean : ∀ᵐ x ∂μ, ∫ y, V (x,y) ∂μ = 0

def four (V : X × X → ℝ) (z : (X × X) × (X × X)) :=
  V (z.1.1,z.2.1) - V (z.1.1,z.2.2) - V (z.1.2,z.2.1) + V (z.1.2,z.2.2)

def pairSum (V : X × X → ℝ) (x : Fin n → X) : ℝ :=
  (∑ i, ∑ j, off V i j x) / (n:ℝ)

theorem pairSum_int (h : Integrable V (μ.prod μ)) (n : ℕ) :
    Integrable (fun x => pairSum V x) (law n μ) :=
  (integrable_finsetSum univ (fun i _ =>
    integrable_finsetSum univ (fun j _ => off_int h i j))).div_const _

theorem pairSum_test (h : Integrable V (μ.prod μ)) (w : Test (Fin n → X)) :
    ∫ x, pairSum V x * w x ∂law n μ =
      (∑ i, ∑ j, ∫ x, off V i j x * w x ∂law n μ) / (n:ℝ) := by
  simp_rw [pairSum,div_mul_eq_mul_div, sum_mul]
  rw [integral_div, integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => w.mul (off_int h i j)]
  simp_rw [integral_finsetSum _ fun j _ => w.mul (off_int h _ j)]

theorem four_int (h : Integrable V (μ.prod μ)) :
    Integrable (four V) ((μ.prod μ).prod (μ.prod μ)) := by
  have f := measurePreserving_fst (μ := μ) (ν := μ)
  have s := measurePreserving_snd (μ := μ) (ν := μ)
  exact ((((f.prod f).integrable_comp_of_integrable h).sub
    ((f.prod s).integrable_comp_of_integrable h)).sub
    ((s.prod f).integrable_comp_of_integrable h)).add
    ((s.prod s).integrable_comp_of_integrable h)

theorem four_sq (h : Integrable V (μ.prod μ))
    (h₂ : Integrable (fun z => V z ^ 2) (μ.prod μ)) :
    Integrable (fun z => (four V z)^2) ((μ.prod μ).prod (μ.prod μ)) ∧
    ∫ z, (four V z)^2 ∂(μ.prod μ).prod (μ.prod μ) ≤ 16 * ∫ z, V z ^ 2 ∂μ.prod μ := by
  have f := measurePreserving_fst (μ := μ) (ν := μ)
  have s := measurePreserving_snd (μ := μ) (ν := μ)
  let g := fun z => V z ^ 2
  let S := fun z : (X × X) × (X × X) =>
    4 * (g (z.1.1,z.2.1) + g (z.1.1,z.2.2) + g (z.1.2,z.2.1) + g (z.1.2,z.2.2))
  have hS : Integrable S ((μ.prod μ).prod (μ.prod μ)) :=
    (((((f.prod f).integrable_comp_of_integrable h₂).add
    ((f.prod s).integrable_comp_of_integrable h₂)).add
    ((s.prod f).integrable_comp_of_integrable h₂)).add
    ((s.prod s).integrable_comp_of_integrable h₂)).const_mul 4
  have b (z) : (four V z)^2 ≤ S z := by
    have aux (a b c d : ℝ) : (a-b-c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
      nlinarith [sq_nonneg (a+b), sq_nonneg (c+d), sq_nonneg (a-b+c-d)]
    exact aux _ _ _ _
  have k : Integrable (fun z => (four V z)^2) ((μ.prod μ).prod (μ.prod μ)) :=
    hS.mono' ((four_int h).aestronglyMeasurable.pow 2) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact b _)
  refine ⟨k,(integral_mono k hS b).trans ?_⟩
  have aux {u v : X × X → X} (a : MeasurePreserving u (μ.prod μ) μ)
      (b : MeasurePreserving v (μ.prod μ) μ) :
      Integrable (fun z => g (u z.1,v z.2)) ((μ.prod μ).prod (μ.prod μ)) ∧
      ∫ z, g (u z.1,v z.2) ∂(μ.prod μ).prod (μ.prod μ) = ∫ z, V z ^ 2 ∂μ.prod μ :=
    ⟨(a.prod b).integrable_comp_of_integrable h₂, mp_int (a.prod b) h₂⟩
  obtain ⟨ff,ff'⟩ := aux f f
  obtain ⟨fs,fs'⟩ := aux f s
  obtain ⟨sf,sf'⟩ := aux s f
  obtain ⟨ss,ss'⟩ := aux s s
  unfold S
  erw [integral_const_mul,integral_add ((ff.add fs).add sf) ss,
      integral_add' (ff.add fs) sf, integral_add' ff fs, ff',fs',sf',ss']
  linarith

namespace Centered

theorem total (h : Centered μ V) : ∫ z, V z ∂μ.prod μ = 0 := by
  rw [integral_prod _ h.int, integral_congr_ae h.mean, integral_zero]

omit [IsProbabilityMeasure μ] in
theorem flip_mean (h : Centered μ V) : ∀ᵐ y ∂μ, ∫ x, V (x,y) ∂μ = 0 := by
  filter_upwards [h.mean] with y hy
  exact (integral_congr_ae (ae_of_all μ fun x => h.symm x y)).trans hy

private theorem ghost (h : Centered μ V) {i j : Fin n} (ij : i ≠ j) :
    ∀ᵐ x ∂law n μ, ∫ y, four V ((x i,y i),(x j,y j)) ∂law n μ = V (x i,x j) := by
  filter_upwards [(mp_eval μ i).quasiMeasurePreserving.ae h.mean,
    (mp_eval μ j).quasiMeasurePreserving.ae h.flip_mean,
    (mp_eval μ i).quasiMeasurePreserving.ae h.int.prod_right_ae,
    (mp_eval μ j).quasiMeasurePreserving.ae h.int.prod_left_ae] with x hi hj fi fj
  have c : Integrable (fun _ : Fin n → X => V (x i,x j)) (law n μ) := integrable_const _
  have a : Integrable (fun y => V (x i,y j)) (law n μ) :=
    (mp_eval μ j).integrable_comp_of_integrable fi
  have b : Integrable (fun y => V (y i,x j)) (law n μ) :=
    (mp_eval μ i).integrable_comp_of_integrable fj
  have d : Integrable (fun y => V (y i,y j)) (law n μ) :=
    (mp_pair μ ij).integrable_comp_of_integrable h.int
  unfold four
  erw [integral_add ((c.sub a).sub b) d, integral_sub' (c.sub a) b, integral_sub' c a,
    mp_int (mp_eval μ j) fi, mp_int (mp_eval μ i) fj, mp_int (mp_pair μ ij) h.int,
    h.total, hi,hj]
  simp

theorem ghost_pair (h : Centered μ V) (i j : Fin n) (w : Test (Fin n → X)) :
    ∫ z, off (four V) i j z * w (fun l => (z l).1) ∂law n (μ.prod μ) =
      ∫ x, off V i j x * w x ∂law n μ := by
  by_cases ij : i = j
  · simp [off,ij]
  have hi : Integrable (fun z => off (four V) i j z * w (fun l => (z l).1))
      (law n (μ.prod μ)) :=
    (w.comp (mp_fst μ).measurable).mul (off_int (four_int h.int) i j)
  have f := mp_zip (ι := Fin n) μ
  rw [← mp_int f hi]
  refine (integral_prod _ (f.integrable_comp_of_integrable hi)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [h.ghost ij] with x hx
  simp only [Function.comp_apply,off,ij,↓reduceIte, integral_mul_const,hx]

theorem ghost_sum (h : Centered μ V) (w : Test (Fin n → X)) :
    ∫ z, pairSum (four V) z * w (fun l => (z l).1) ∂law n (μ.prod μ) =
      ∫ x, pairSum V x * w x ∂law n μ := by
  have eq := pairSum_test (four_int h.int) (w.comp (mp_fst μ).measurable)
  simp only [Test.comp_apply,h.ghost_pair] at eq
  exact eq.trans (pairSum_test h.int w).symm

end Centered
end KacLandau
end
