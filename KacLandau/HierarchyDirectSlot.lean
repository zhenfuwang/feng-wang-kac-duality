import KacLandau.HierarchyDirectYoung
import KacLandau.HierarchyIdentifyCharge

/-! # The gradient inequality in each of the original insertion slots -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}

def slice (φ : Config (n+1) → ℝ) (i : Fin (n+1)) (x : Config n) (y : Velocity) :=
  φ (i.insertNth y x)

theorem insertion (i : Fin (n+1)) (x : Config n) :
    (fun y : Velocity => (i.insertNth y x : Config (n+1))) =
      fun y => (i.insertNth 0 x : Config (n+1)) +
        (ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Velocity) i) y := by
  funext y j
  cases j using Fin.succAboveCases i
  · simp
  · simp [Fin.succAbove_ne]

theorem slice_deriv (h : ContDiff ℝ 2 φ) (i : Fin (n+1)) (x : Config n) (y : Velocity) :
    grad (slice φ i x) y = spatialGradient φ i (i.insertNth y x) := by
  funext j
  let E := ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Velocity) i
  have e (z) : HasFDerivAt (fun v : Velocity => (i.insertNth v x : Config (n+1))) E z := by
    rw [insertion]
    exact (E.hasFDerivAt (x := z)).const_add _
  exact dir_comp (basis j) y _ e (h.differentiable (by decide))

theorem section_of (p : Spatial γ P.val) (y : ∀ x, 0 < P x)
    (h : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (i : Fin (n+1)) (x : Config n) :
    Section γ P (slice φ i x) := by
  refine ⟨p,y,h.comp (f := fun v : Velocity => (i.insertNth v x : Config (n+1))) ?_,?_⟩
  · rw [insertion]
    fun_prop
  refine HasCompactSupport.intro (k.isCompact.image (continuous_apply i))
    fun z hz => image_eq_zero_of_notMem_tsupport (f := φ) fun u => hz ⟨_,u,?_⟩
  simp

def loss (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ)
    (φ ψ : Config (n+1) → ℝ) :=
  bilinear γ P φ ψ + samePair P.prob (rest γ P b) φ ψ

def cost (γ : ℝ) (P : PDF Velocity) (φ : Config n → ℝ) (i : Fin n) (x : Config n) :=
  form (aBar γ P.val (x i)) (spatialGradient φ i x) (spatialGradient φ i x)

theorem cost_int (p : Spatial γ P.val) (h : ContDiff ℝ 2 φ) (k : HasCompactSupport φ)
    (i : Fin (n+1)) : Integrable (cost γ P φ i) (law (n+1) P.prob) := by
  unfold cost form contract KacLandau.outer
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => ?_
  have a := (p.da j l).continuous.comp (continuous_apply i (A := fun _ => Velocity))
  exact (a.mul (((dir_d (axis i j) h).continuous).mul
    (dir_d (axis i l) h).continuous)).integrable_of_hasCompactSupport
    (Moll.dir_compact (axis i j) k).mul_right.mul_left

theorem regular (p : Spatial γ P.val) (y : ∀ x, 0 < P x)
    (h : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (i : Fin (n+1)) :
    Identify.RegularTest γ P (φ ∘ place i) := by
  obtain ⟨C,d⟩ := k.exists_bound_of_continuous h.continuous
  refine ⟨h.continuous.measurable.comp (place_mp P i).measurable,
    ⟨C,fun x => (Real.norm_eq_abs _).symm.le.trans (d _)⟩,fun x => ?_⟩
  simp only [Function.comp_apply,place_insert]
  exact (section_of p y h k i x).profile

theorem rest_lp (s : Good γ M L P b) : MemLp (rest γ P b) 2 (P.prob.prod P.prob) :=
  (s.one.sub s.two).sub s.interaction

theorem slot_sign (p : Spatial γ P.val) (y : ∀ x, 0 < P x) (s : Good γ M L P b)
    (h : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (i : Fin (n+1)) :
    0 ≤ (∫ x, cost γ P φ i x ∂law (n+1) P.prob) +
      loss γ P b (φ ∘ place i) (φ ∘ place i) := by
  have l := regular p y h k i
  have m := Identify.bounded_mem l.1 l.2.1 P
  obtain ⟨j,z⟩ := Identify.charge_flat s.density l l.1 m
  obtain ⟨r,v⟩ := Identify.same_flat (rest_lp s) m l.1 l.2.1
  have a := cost_int p h k i
  have d := (place_mp P i).comp (split_mp P n)
  have t := d.integrable_comp_of_integrable a
  rw [loss,z,v,← mp_int d a,integral_prod _ j,integral_prod_symm _ r]
  erw [integral_prod (fun z => cost γ P φ i (place i (prependVelocity z.2 z.1))) t]
  erw [← integral_add j.integral_prod_left r.integral_prod_right,
    ← integral_add t.integral_prod_left (j.integral_prod_left.add r.integral_prod_right)]
  refine integral_nonneg fun x => ?_
  have w := section_sign (section_of p y h k i x) b
  simp only [cost,Function.comp_apply,split,against,Identify.leftVal,Identify.rightVal,
    place_insert,Fin.insertNth_apply_same]
  simp only [slice_deriv h] at w
  unfold weighted at w
  simp only [slice,kernelPair] at w
  simp only [Pi.zero_apply,Pi.add_apply]
  simpa only [mul_left_comm,mul_comm,mul_assoc] using w

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
