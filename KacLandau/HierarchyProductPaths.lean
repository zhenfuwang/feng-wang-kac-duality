import KacLandau.HierarchyPositive
import KacLandau.HierarchySliceIdentify
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Product tests on every positive time strip -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

structure Positive (f : Curve) (a : ScalarField) : Prop extends Regular f a where
  pos : ∀ t, 0 < t → ∀ x, 0 < f t x

theorem positive_reference (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0)) :
    Positive f a := ⟨(h.reference mom).toRegular, fun _ ht => h.strictly_positive mom ht⟩

theorem Positive.tensor (p : Positive f a) (ht : 0 < t) (x : Config n) :
    0 < (f t).tensor n x := by
  rw [PDF.tensor_apply]
  exact Finset.prod_pos fun i _ => p.pos _ ht _

structure Packet (n : ℕ) where
  g : Factors n
  prof : ∀ i, Profile (g i).val
  compact : ∀ i, HasCompactSupport (g i).val

abbrev Space (n : ℕ) := Lp ℝ 2 (volume : Measure (Config n))
abbrev Time := Ioi (0:ℝ)

theorem dist_formula {u w : Config n → ℝ} (i : MemLp u 2) (j : MemLp w 2) :
    dist (i.toLp u) (j.toLp w) ^ 2 = ∫ x, (u x - w x)^2 := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,← MemLp.toLp_sub,l2_prod]
  simp only [Pi.sub_apply,sq]

namespace Packet
variable (u : Packet n) (p : Positive f a)

theorem has_window (dp : 0 < δ) (T : ℝ) (p : Positive f a) :
    ∃ w : Window f δ T n, w.g = u.g := by
  let K : Set (Config n) := univ.pi fun i => tsupport (u.g i).val
  have k : IsCompact K := isCompact_univ_pi fun i => (u.compact i).isCompact
  let J := Icc δ T ×ˢ K
  have c : ContinuousOn (fun y : ℝ × Config n => (f y.1).tensor n y.2) J := by
    intro y hy
    exact (Trace.tensor_joint p.toRegular (dp.trans_le hy.1.1) y.2).continuousWithinAt
  have e (t) (ht : t ∈ Icc δ T) (x) (hx : product u.g x ≠ 0) : (t,x) ∈ J :=
    ⟨ht,fun i _ => subset_tsupport _ (fun z => hx (Finset.prod_eq_zero (Finset.mem_univ i) z))⟩
  by_cases j : J.Nonempty
  · obtain ⟨y,hy,m⟩ := (isCompact_Icc.prod k).exists_isMinOn j c
    exact ⟨⟨u.g,u.prof,_,p.tensor (dp.trans_le hy.1.1) y.2,fun t ht x hx => m (e t ht x hx)⟩,rfl⟩
  exact ⟨⟨u.g,u.prof,1,one_pos,fun t ht x hx => (j ⟨_,e t ht x hx⟩).elim⟩,rfl⟩

def window (dp : 0 < δ) (T : ℝ) := (u.has_window dp T p).choose

theorem window_g (dp : 0 < δ) (T : ℝ) : (u.window p dp T).g = u.g :=
  (u.has_window dp T p).choose_spec

theorem dominates (dp : 0 < δ) (T : ℝ) (p : Positive f a) :
    ∃ B : ℝ, ∀ t ∈ Icc δ T, ∀ x, product u.g x ≤ B * (f t).tensor n x := by
  have j := patch_domination _ (u.window p dp T).profile
    (u.window p dp T).positive (u.window p dp T).lower
  rw [u.window_g] at j
  exact j

theorem lp (t : Time) (p : Positive f a) : MemLp (rootTest f u.g t) 2 := by
  obtain ⟨_,d⟩ := u.dominates t.2 t p
  exact rootTest_l2 (d t (left_mem_Icc.mpr le_rfl))

def path : C(Time,Space n) where
  toFun t := (u.lp t p).toLp _
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨_,d⟩ := u.dominates (half_pos t.2) ((t:ℝ)+1) p
    have ht : (t : ℝ) ∈ Ioo ((t:ℝ)/2) ((t:ℝ)+1) := ⟨half_lt_self t.2,lt_add_one _⟩
    have l := rootTest_tendsto p.toRegular t.2 (l := 𝓝 (t:ℝ)) le_rfl
      (Ioo_subset_Icc_self ht) (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self) d
    apply tendsto_iff_dist_tendsto_zero.mpr
    have r := (l.comp (continuous_subtype_val.continuousAt (x := t))).sqrt
    rw [Real.sqrt_zero] at r
    refine r.congr fun s => ?_
    simp only [Function.comp_apply,← dist_formula (u.lp t p) (u.lp s p),
      Real.sqrt_sq dist_nonneg,dist_comm]

end Packet

end KacLandau.Hierarchy.Bridge
end
