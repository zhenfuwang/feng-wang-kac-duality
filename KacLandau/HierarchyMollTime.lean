import KacLandau.HierarchyMollTest

/-! # Square-integrable regularized space-time fields -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Compactness

variable {n : ℕ} {ι : Type} [Fintype ι] {T : ℝ}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ}

abbrev space (n : ℕ) (T : ℝ) := (times T).prod (volume : Measure (Config n))

structure Field (T : ℝ) (u : ℝ → Config n → ℝ) : Prop where
  joint : Measurable (Function.uncurry u)
  lp : MemLp (Function.uncurry u) 2 (space n T)
  int : ∀ t, Integrable (u t)

theorem Field.slices (p : Field T u) :
    ∀ᵐ t ∂times T, MemLp (u t) 2 volume :=
  slices_l2 p.lp

theorem Field.square (p : Field T u) :
    Integrable (fun t => Moll.square (u t)) (times T) :=
  p.lp.integrable_sq.integral_prod_left

theorem Field.times_bounded (p : Field T u) {w : ℝ → Config n → ℝ}
    (h : Measurable (Function.uncurry w)) {B : ℝ} (b : ∀ t x, ‖w t x‖ ≤ B) :
    Field T (fun t x => w t x * u t x) := by
  refine ⟨h.mul p.joint,?_,fun t => (p.int t).bdd_mul
    ((h.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ (b t))⟩
  have q : MemLp (Function.uncurry w) ⊤ (space n T) :=
    memLp_top_of_bound h.aestronglyMeasurable B (ae_of_all _ fun z => b z.1 z.2)
  exact p.lp.mul q

def conv (g : Config n → ℝ) (u : ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  (u z.1 ⋆[ContinuousLinearMap.mul ℝ ℝ] g) z.2

theorem Field.meas_conv (p : Field T u) {g : Config n → ℝ} (d : Continuous g) :
    Measurable (conv g u) := by
  let R (z : ℝ × Config n) (y : Config n) := u z.1 y * g (z.2 - y)
  have m : Measurable (Function.uncurry R) :=
    (p.joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (d.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right.measurable

theorem Field.positive_conv (p : Field T u) {g : Config n → ℝ} (d : Continuous g)
    (k : HasCompactSupport g) (z : ∀ x, 0 ≤ g x) :
    MemLp (conv g u) 2 (space n T) := by
  have m := (p.meas_conv d).aestronglyMeasurable (μ := space n T)
  apply (memLp_two_iff_integrable_sq m).mpr
  have c := (m.aemeasurable.pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff c).mpr ⟨?_,?_⟩
  · filter_upwards [p.slices] with t ht
    exact (convolution_bound (p.int t) ht d k z).1.integrable_sq
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine (p.square.mul_const ((∫ y, g y)^2)).mono_nonneg
    c.integral_prod_right' (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [p.slices] with t ht
  exact (convolution_bound (p.int t) ht d k z).2

theorem Field.conv_lp (p : Field T u) {g : Config n → ℝ} (d : Continuous g)
    (k : HasCompactSupport g) :
    MemLp (conv g u) 2 (space n T) := by
  have y : Field T (fun t x => |u t x|) := ⟨continuous_abs.measurable.comp p.joint,p.lp.abs,fun t => (p.int t).abs⟩
  apply (y.positive_conv d.abs (k.comp_left (g := fun x : ℝ => |x|) (by simp))
    (fun _ => abs_nonneg _)).mono' (p.meas_conv d).aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  simp only [conv,convolution_mul,Real.norm_eq_abs]
  simpa only [abs_mul] using
    (abs_integral_le_integral_abs (f := fun x => u z.1 x * g (z.2 - x)) (μ := volume))

def smoothed (m : ℕ) (u : ℝ → Config n → ℝ) := conv (kernel m) u

def forcing (e : ι → Config n) (m : ℕ) (A : ι → ι → ℝ → Config n → ℝ)
    (F : ι → ℝ → Config n → ℝ) (G u : ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  rhs e m (fun i j => A i j z.1) (fun i => F i z.1) (G z.1) (u z.1) z.2

theorem Field.smooth_lp (p : Field T u) (m : ℕ) :
    MemLp (smoothed m u) 2 (space n T) :=
  p.conv_lp (kernel_smooth m).continuous (kernel_compact m)

theorem Field.grad_lp (p : Field T u) (m : ℕ) (v : Config n) :
    MemLp (fun z : ℝ × Config n => dir v (mollify m (u z.1)) z.2) 2 (space n T) := by
  simp only [mollify,conv_deriv v (p.int _) (kernel_smooth m) (kernel_compact m)]
  exact p.conv_lp (dir_d v (kernel_two m)).continuous (dir_compact v (kernel_compact m))

theorem forcing_lp (e : ι → Config n) (m : ℕ)
    (a : ∀ i j, Field T (fun t y => A i j t y * u t y))
    (f : ∀ i, Field T (F i)) (g : Field T G) :
    MemLp (forcing e m A F G u) 2 (space n T) := by
  let B (i j : ι) := conv (dir (e i) (dir (e j) (kernel m))) (fun t y => A i j t y * u t y)
  let R (i : ι) := conv (dir (e i) (kernel m)) (F i)
  have b (i j : ι) : MemLp (B i j) 2 (space n T) :=
    (a i j).conv_lp (dir_cont _ (dir_d _ (kernel_two m)))
      (dir_compact _ (dir_compact _ (kernel_compact m)))
  have r (i : ι) : MemLp (R i) 2 (space n T) :=
    (f i).conv_lp (dir_d _ (kernel_two m)).continuous (dir_compact _ (kernel_compact m))
  have w (i) := (memLp_finsetSum Finset.univ (f := B i) (fun j _ => b i j)).sub (r i)
  refine ((g.smooth_lp m).sub (memLp_finsetSum Finset.univ
    (f := fun i z => (∑ j, B i j z) - R i z) (fun i _ => w i))).ae_eq ?_
  refine ae_of_all _ fun z => ?_
  exact (rhs_eq e m (fun i j => (a i j).int z.1) (fun i => (f i).int z.1)
    (G z.1) z.2).symm

end KacLandau.Hierarchy.Bridge.Moll
end
