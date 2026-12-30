import KacLandau.HierarchyMollProducts

/-! # The weak product rule and the limit of the regularized flux -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Compactness

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G a : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {D : ℝ × Config n → ℝ} {v : Config n}

abbrev partialAt (v : Config n) (a : ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  dir v (a z.1) z.2

structure Coefficient (v : Config n) (a : ℝ → Config n → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ 1 (a t)
  joint : Measurable (Function.uncurry a)
  derivative : Measurable (partialAt v a)
  bound : ∃ M : ℝ, ∀ z, ‖Function.uncurry a z‖ ≤ M
  first : ∃ M : ℝ, ∀ z, ‖partialAt v a z‖ ≤ M

def productDerivative (v : Config n) (a u : ℝ → Config n → ℝ)
    (D : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  Function.uncurry a z * D z + partialAt v a z * Function.uncurry u z

theorem Coefficient.product_lp (c : Coefficient v a) (p : Field T u)
    (l : MemLp D 2 (space n T)) :
    MemLp (productDerivative v a u D) 2 (space n T) :=
  (Strong.bound_mul l c.joint.aestronglyMeasurable c.bound.choose_spec).add
    (Strong.bound_mul p.lp c.derivative.aestronglyMeasurable c.first.choose_spec)

theorem WeakDerivative.product (w : WeakDerivative v T u D) (p : Field T u)
    (l : MemLp D 2 (space n T)) (c : Coefficient v a) :
    WeakDerivative v T (fun t x => a t x * u t x) (productDerivative v a u D) := by
  intro φ d k b g
  let ψ (t : ℝ) (x : Config n) := a t x * φ t x
  have q : MemLp (Function.uncurry ψ) 2 (space n T) :=
    Strong.bound_mul b c.joint.aestronglyMeasurable c.bound.choose_spec
  have j : MemLp (fun z : ℝ × Config n => dir v (ψ z.1) z.2) 2 (space n T) := by
    have x := Strong.bound_mul g c.joint.aestronglyMeasurable c.bound.choose_spec
    have y := Strong.bound_mul b c.derivative.aestronglyMeasurable c.first.choose_spec
    refine (x.add y).ae_eq (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,Function.uncurry,partialAt,ψ,dir_mul _ _
      ((c.smooth _).differentiable one_ne_zero) ((d _).differentiable one_ne_zero)]
    ring
  have y := w ψ (fun t => (c.smooth t).mul (d t)) (fun t => (k t).mul_left) q j
  have t : MemLp (Function.uncurry (fun t x => a t x * u t x)) 2 (space n T) :=
    Strong.bound_mul p.lp c.joint.aestronglyMeasurable c.bound.choose_spec
  let B (z : ℝ × Config n) := partialAt v a z * Function.uncurry u z * Function.uncurry φ z
  have bi : Integrable B (space n T) :=
    (Strong.bound_mul p.lp c.derivative.aestronglyMeasurable c.first.choose_spec).integrable_mul b
  let X (z : ℝ × Config n) := D z * Function.uncurry ψ z
  let Y (z : ℝ × Config n) := Function.uncurry u z * partialAt v ψ z
  let Z (z : ℝ × Config n) := a z.1 z.2 * u z.1 z.2 * partialAt v φ z
  have xi : Integrable X (space n T) := l.integrable_mul q
  have yi : Integrable Y (space n T) := p.lp.integrable_mul j
  have zi : Integrable Z (space n T) := t.integrable_mul g
  have eq : (∫ z, X z ∂space n T) = -∫ z, Y z ∂space n T := by
    rw [integral_prod _ xi,integral_prod _ yi]
    exact y
  have e : (∫ z, Y z ∂space n T) =
      (∫ z, Z z ∂space n T) + ∫ z, B z ∂space n T := by
    rw [← integral_add zi bi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Y,Z,B,partialAt,ψ,Function.uncurry,dir_mul _ _
      ((c.smooth _).differentiable one_ne_zero) ((d _).differentiable one_ne_zero)]
    ring
  have m : (∫ t, ∫ x, productDerivative v a u D (t,x) * φ t x ∂volume ∂times T) =
      (∫ z, X z ∂space n T) + ∫ z, B z ∂space n T := by
    rw [← integral_add xi bi,integral_prod _ (xi.fun_add bi)]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [productDerivative,X,ψ,B,Function.uncurry]
    ring
  rw [m,eq,e,integral_prod _ zi]
  change _ = -(∫ t, ∫ x, Z (t,x) ∂volume ∂times T)
  ring

def limitingFlux (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (F : ι → ℝ → Config n → ℝ) (u : ℝ → Config n → ℝ)
    (D : ι → ℝ × Config n → ℝ) (i : ι) (z : ℝ × Config n) :=
  (∑ j, productDerivative (e j) (A i j) u (D j) z) - F i z.1 z.2

def smoothedFlux (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (F : ι → ℝ → Config n → ℝ) (u : ℝ → Config n → ℝ)
    (i : ι) (m : ℕ) (z : ℝ × Config n) :=
  flux e m (fun i j => A i j z.1) (fun i => F i z.1) (u z.1) i z.2

theorem Local.flux_strong (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j)) {D : ι → ℝ × Config n → ℝ}
    (l : ∀ i, MemLp (D i) 2 (space n T)) (d : ∀ i, Measurable (D i))
    (w : ∀ i, WeakDerivative (e i) T u (D i)) (i : ι) :
    Strong (space n T) (smoothedFlux e A F u i) (limitingFlux e A F u D i) := by
  let U (j : ι) := fun t x => A i j t x * u t x
  have y (j : ι) : Strong (space n T) (fun m => gradient (e j) m (U j))
      (productDerivative (e j) (A i j) u (D j)) :=
    ((w j).product h.field (l j) (c i j)).strong (h.product i j)
      ((c i j).product_lp h.field (l j)) (((c i j).joint.mul (d j)).add
        ((c i j).derivative.mul h.field.joint))
  exact (Strong.sum Finset.univ y).sub (regularize_strong (h.first i).joint (h.first i).lp)

end KacLandau.Hierarchy.Bridge.Moll
end
