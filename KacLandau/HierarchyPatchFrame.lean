import KacLandau.HierarchyPatchGram

/-! # Energy of a projection onto moving localized product tests

The projected coefficients solve the normal equations with time-dependent
Gram matrix. Differentiating those equations puts the variation of the
weight back into the energy identity with a positive sign. Only the
finitely many scalar pairings in the projection need time regularity.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge

variable {γ δ T t : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}

theorem ac_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ → ℝ)
    (c : ∀ i, AbsolutelyContinuousOnInterval (w i) δ T) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, w i t) δ T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact contDiffOn_const.absolutelyContinuousOnInterval
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (c i).fun_add ih

structure Frame (γ δ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (n m : ℕ) where
  positive : 0 < δ
  lt : δ < T
  u : Fin m → Window f δ T n
  Z : Fin m → ℝ → ℝ
  rate : ∀ i, PatchRate γ δ T f a (u i).g v (Z i)
  trace : ∀ i, WeakTrace δ T (Trace.productPair v (u i).g) (Z i)

theorem LocalLimit.frame (h : LocalLimit γ T f a v n) (dp : 0 < δ) (dt : δ < T)
    (u : Fin m → Window f δ T n) : ∃ F : Frame γ δ T f a v n m, F.u = u := by
  choose Z r c using fun i => h.products (u i).g (u i).profile dp dt (u i).positive (u i).lower
  exact ⟨⟨dp,dt,u,Z,r,c⟩,rfl⟩

namespace Frame
variable (F : Frame γ δ T f a v n m) (b : Fin m → ℝ → ℝ)

def Y (i : Fin m) := Trace.version T 0 (F.Z i)

def gram (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (F.u i).gram (F.u j) t

def weight (t : ℝ) (i j : Fin m) :=
  weightVariation (f t) (a t) ((F.u i).test t) ((F.u j).test t)

structure Projection : Prop where
  ac : ∀ i, AbsolutelyContinuousOnInterval (b i) δ T
  normal : ∀ t ∈ Icc δ T, ∀ i, ∑ j, b j t * F.gram t i j = F.Y i t

def sol (t : ℝ) (x : Config n) := ∑ i, b i t * (F.u i).test t x

def energy (t : ℝ) := ∑ i, b i t * F.Y i t

def cost (t : ℝ) := 2 * (∑ i, b i t * F.Z i t) +
    ∑ i, b i t * (∑ j, b j t * F.weight t i j)

theorem terminal : F.energy b T = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero_of_right _ (F.trace i).regular.2.1

theorem ac (p : F.Projection b) : AbsolutelyContinuousOnInterval (F.energy b) δ T :=
  ac_sum _ (fun i t => b i t * F.Y i t) fun i => (p.ac i).fun_mul (F.trace i).regular.1

theorem deriv_at (h : Regular f a) (p : F.Projection b) (ht : t ∈ Ioo δ T)
    (db : ∀ i, HasDerivAt (b i) (deriv (b i) t) t)
    (dy : ∀ i, HasDerivAt (F.Y i) (F.Z i t) t) :
    HasDerivAt (F.energy b) (F.cost b t) t := by
  have normal (i) : ∑ j, deriv (b j) t * F.gram t i j =
      F.Z i t + ∑ j, b j t * F.weight t i j := by
    have j : HasDerivAt (fun s => ∑ j, b j s * F.gram s i j)
        (∑ j, (deriv (b j) t * F.gram t i j + b j t * -F.weight t i j)) t :=
      HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun j s => b j s * F.gram s i j)
        (fun j _ => (db j).fun_mul ((F.u i).gram_deriv (F.u j) h F.positive ht))
    have eq : F.Y i =ᶠ[𝓝 t] fun s => ∑ j, b j s * F.gram s i j :=
      (eventually_mem_set.mpr (Icc_mem_nhds ht.1 ht.2)).mono fun s hs => (p.normal s hs i).symm
    have e := (j.congr_of_eventuallyEq eq).unique (dy i)
    simp only [mul_neg,← sub_eq_add_neg,Finset.sum_sub_distrib] at e
    exact sub_eq_iff_eq_add.mp e
  have d : ∑ i, deriv (b i) t * F.Y i t = (∑ i, b i t * F.Z i t) +
      ∑ i, b i t * (∑ j, b j t * F.weight t i j) := by
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add,← normal]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← p.normal t (Ioo_subset_Icc_self ht) i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e : F.gram t j i = F.gram t i j := (F.u j).gram_comm (F.u i) t
    rw [e]
    ring
  have k : HasDerivAt (F.energy b) (∑ i, (deriv (b i) t * F.Y i t + b i t * F.Z i t)) t :=
    HasDerivAt.fun_sum (A := fun i s => b i s * F.Y i s) (u := Finset.univ)
      (fun i _ => (db i).fun_mul (dy i))
  refine k.congr_deriv ?_
  rw [Finset.sum_add_distrib,d,cost]
  ring

theorem derivative (h : Regular f a) (p : F.Projection b) :
    deriv (F.energy b) =ᵐ[volume.restrict (Ioc δ T)] F.cost b := by
  have db : ∀ᵐ t ∂volume, ∀ i, t ∈ uIcc δ T → DifferentiableAt ℝ (b i) t :=
    ae_all_iff.mpr fun i => (p.ac i).ae_differentiableAt
  have dy : ∀ᵐ t ∂volume.restrict (Icc δ T), ∀ i, HasDerivAt (F.Y i) (F.Z i t) t :=
    ae_all_iff.mpr fun i => (F.trace i).regular.2.2
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at dy
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dy,ae_restrict_of_ae db] with t ht y d
  have hu : t ∈ uIcc δ T := by rw [uIcc_of_le F.lt.le]; exact Ioo_subset_Icc_self ht
  exact (F.deriv_at b h p ht (fun i => (d i hu).hasDerivAt) y).deriv

theorem tail (h : Regular f a) (p : F.Projection b) (ht : t ∈ Icc δ T) :
    IntegrableOn (F.cost b) (Ioc t T) ∧ F.energy b t = -(∫ r in Ioc t T, F.cost b r) := by
  have c := (F.ac b p).mono (show uIcc t T ⊆ uIcc δ T by
    rw [uIcc_of_le ht.2,uIcc_of_le F.lt.le]
    exact Icc_subset_Icc_left ht.1)
  have eq := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ht.1 le_rfl) (F.derivative b h p)
  have k := c.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.2,integral_congr_ae eq,F.terminal,zero_sub] at k
  exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mp
    c.intervalIntegrable_deriv).congr_fun_ae eq,by rw [k,neg_neg]⟩

end Frame
end KacLandau.Hierarchy.Bridge
end
