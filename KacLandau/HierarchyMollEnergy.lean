import KacLandau.HierarchyMollTime

/-! # A uniform space-time gradient estimate from distributional testing

The equation is tested only on fixed compact spatial functions and
piecewise affine time ramps reaching the zero terminal trace. At each
scale these tests determine the absolutely continuous representative
of the spatial convolution. Its time pairing has the backward sign.
The resulting estimate does not involve any derivative of the field.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Trace

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ B : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ}

def Equation (e : ι → Config n) (T : ℝ) (A : ι → ι → ℝ → Config n → ℝ)
    (F : ι → ℝ → Config n → ℝ) (G u : ℝ → Config n → ℝ) :=
  ∀ ψ : Config n → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    Ramps T (fun t => ∫ x, u t x * ψ x)
      (fun t => action e (fun i j => A i j t) (fun i => F i t) (G t) (u t) ψ) 0

theorem time_sign {y z : ℝ → ℝ} (tp : 0 < T) (e : Ramps T y z 0)
    (i : Integrable y (times T)) (j : Integrable z (times T)) :
    (∫ t, y t * z t ∂times T) ≤ 0 := by
  have a := (intervalIntegrable_iff_integrableOn_Icc_of_le tp.le).mpr i
  have b := (intervalIntegrable_iff_integrableOn_Icc_of_le tp.le).mpr j
  have d := version_deriv 0 b
  have h := version_ac 0 b
  have eq : (fun t => y t * z t) =ᵐ[times T]
      fun t => version T 0 z t * deriv (version T 0 z) t := by
    filter_upwards [e.recover tp a b,ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae d] with t ht it jt
    rw [ht,(jt (by rwa [uIcc_of_le tp.le])).deriv]
  rw [integral_congr_ae eq,times,← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le tp.le]
  have q := h.integral_mul_deriv_eq_deriv_mul h
  simp only [version_end,zero_mul,mul_comm (deriv _ _)] at q
  linarith only [q,sq_nonneg (version T 0 z 0)]

theorem time_sections {y : ℝ × Config n → ℝ} (i : MemLp y 2 (space n T)) :
    ∀ᵐ x, Integrable (fun t => y (t,x)) (times T) := by
  unfold space at i
  filter_upwards [i.integrable_sq.prod_left_ae,i.aestronglyMeasurable.prodMk_right]
    with x j m
  exact ((memLp_two_iff_integrable_sq m).mpr j).integrable (by norm_num)

theorem pairing_sign (e : ι → Config n) (m : ℕ) (tp : 0 < T)
    (p : Field T u) (a : ∀ i j, Field T (fun t y => A i j t y * u t y))
    (f : ∀ i, Field T (F i)) (g : Field T G) (eq : Equation e T A F G u) :
    Integrable (fun t => ∫ x, smoothed m u (t,x) * forcing e m A F G u (t,x)) (times T) ∧
      (∫ t, ∫ x, smoothed m u (t,x) * forcing e m A F G u (t,x) ∂volume ∂times T) ≤ 0 := by
  have l := p.smooth_lp m
  have r := forcing_lp e m a f g
  have i : Integrable (fun z => smoothed m u z * forcing e m A F G u z)
      ((times T).prod volume) := l.integrable_mul r
  refine ⟨i.integral_prod_left,?_⟩
  rw [← integral_prod _ i,integral_prod_symm _ i]
  refine integral_nonpos_of_ae ?_
  filter_upwards [time_sections l,time_sections r] with x ht it
  refine time_sign tp ?_ ht it
  have z := eq _ (translate_two m x) (translate_compact m x)
  have d : (fun t => forcing e m A F G u (t,x)) =
      fun t => action e (fun i j => A i j t) (fun i => F i t) (G t) (u t) (translate m x) :=
    funext fun t => rhs_test e m (fun i j => (a i j).int t) (fun i => (f i).int t) (G t) x
  rw [d]
  exact z

def cost (e : ι → Config n) (C : ℝ≥0) (κ : ℝ) (F : ι → ℝ → Config n → ℝ)
    (G u : ℝ → Config n → ℝ) (t : ℝ) :=
  budget e C κ (fun i => F i t) (G t) (u t)

theorem cost_int (e : ι → Config n) (C : ℝ≥0) (κ : ℝ)
    (p : Field T u) (f : ∀ i, Field T (F i)) (g : Field T G) :
    Integrable (cost e C κ F G u) (times T) := by
  have j : Integrable (fun t => ∑ i, commConstant C (e i) * square (u t)) (times T) :=
    integrable_finsetSum Finset.univ fun i _ => p.square.const_mul _
  have l (i : ι) : Integrable (fun t => allowance e C (fun j => F j t) (u t) i) (times T) :=
    ((j.const_mul (Fintype.card ι : ℝ)).const_mul 2).add ((f i).square.const_mul 2)
  exact (integrable_finsetSum Finset.univ fun i _ => l i).add ((p.square.add g.square).const_mul κ)

theorem dissipation_int (e : ι → Config n) (m : ℕ) (p : Field T u) :
    Integrable (fun t => dissipation e (mollify m (u t))) (times T) :=
  integrable_finsetSum Finset.univ fun i _ => (p.grad_lp m (e i)).integrable_sq.integral_prod_left

structure Local (e : ι → Config n) (T κ : ℝ) (C : ℝ≥0)
    (A : ι → ι → ℝ → Config n → ℝ) (F : ι → ℝ → Config n → ℝ)
    (G u : ℝ → Config n → ℝ) : Prop where
  tp : 0 < T
  kp : 0 < κ
  field : Field T u
  compact : ∀ᵐ t ∂times T, HasCompactSupport (u t)
  product : ∀ i j, Field T (fun t y => A i j t y * u t y)
  lip : ∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (A i j t)
  elliptic : ∀ᵐ t ∂times T, Elliptic κ (fun i j => A i j t)
  first : ∀ i, Field T (F i)
  scalar : Field T G
  equation : Equation e T A F G u

variable {e : ι → Config n}

theorem Local.gradient_estimate (h : Local e T κ C A F G u) (m : ℕ) :
    κ^2 * (∫ t, dissipation e (mollify m (u t)) ∂times T) ≤
      ∫ t, cost e C κ F G u t ∂times T := by
  obtain ⟨i,d⟩ := pairing_sign e m h.tp h.field h.product h.first h.scalar h.equation
  have b := cost_int e C κ h.field h.first h.scalar
  let H (t : ℝ) := ∫ x, smoothed m u (t,x) * forcing e m A F G u (t,x)
  have j : (∫ t, κ^2 * dissipation e (mollify m (u t)) ∂times T) ≤
      ∫ t, 2*κ * H t + cost e C κ F G u t ∂times T := by
    refine integral_mono_ae (f := fun t => κ^2 * dissipation e (mollify m (u t)))
      (g := fun t => 2*κ * H t + cost e C κ F G u t)
      ((dissipation_int e m h.field).const_mul _)
      ((i.const_mul (2*κ)).add b) ?_
    have s : ∀ᵐ t ∂times T, ∀ i, MemLp (F i t) 2 volume :=
      ae_all_iff.mpr fun i => (h.first i).slices
    filter_upwards [h.field.slices,h.compact,h.lip,h.elliptic,s,h.scalar.slices]
      with t ht ct lt et ft gt
    exact estimate (A := fun i j => A i j t) (F := fun i => F i t) (G := G t)
      (u := u t) (C := C) (κ := κ) e m (h.field.int t) ht ct (fun i j => (h.product i j).int t)
      lt h.kp.le et (fun i => (h.first i).int t) ft (h.scalar.int t) gt
  rw [integral_const_mul,integral_add (f := fun t => 2*κ * H t) (i.const_mul _) b,
    integral_const_mul] at j
  exact j.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) h.kp.le) d))

end KacLandau.Hierarchy.Bridge.Moll
end
