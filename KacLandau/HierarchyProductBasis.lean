import KacLandau.HierarchyProductPaths
import KacLandau.HierarchySliceRoots

/-! # One countable independent family, total at every positive time -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

open TopologicalSpace

abbrev PathSpace (n : ℕ) := C(Time,Space n)

theorem countable_products (p : Positive f a) (n : ℕ) :
    ∃ U : Set (PathSpace n), U.Countable ∧ U ⊆ range (fun u : Packet n => u.path p) ∧
      LinearIndependent ℝ (fun u : U => u.val) ∧
      ∀ t : Time, (Submodule.span ℝ (range (fun u : U => u.val t))).topologicalClosure = ⊤ := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let _ : LocallyCompactSpace Time := isOpen_Ioi.locallyCompactSpace
  obtain ⟨s,c,i,j⟩ := exists_countable_dense_subset (range (fun u : Packet n => u.path p))
  obtain ⟨U,b,e,h⟩ := exists_linearIndependent ℝ s
  refine ⟨U,c.mono b,b.trans i,h,fun t => Submodule.topologicalClosure_eq_top_iff.mpr ?_⟩
  apply eq_bot_iff.mpr
  intro w hw
  have z : s ⊆ {u : PathSpace n | ⟪w,u t⟫ = 0} := by
    intro u hu
    have m : u ∈ Submodule.span ℝ U := e.symm ▸ Submodule.subset_span hu
    change ⟪w,u t⟫ = 0
    clear hu
    induction m using Submodule.span_induction with
    | mem x hx =>
      exact (Submodule.mem_orthogonal' _ w).mp hw _ (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
    | zero => simp
    | add x y _ _ a b => simp [inner_add_right,a,b]
    | smul a x _ k => simp [real_inner_smul_right,k]
  have r := closure_minimal z (isClosed_eq
    (continuous_const.inner (continuous_eval_const t)) continuous_const)
  have y := orthogonal_roots p.toRegular t.2 (Lp.stronglyMeasurable w).measurable
    (Lp.memLp w) (by
      intro g pr co δ L _ _ _ _
      let u : Packet n := ⟨g,pr,co⟩
      have q : ⟪w,u.path p t⟫ = 0 := r (j ⟨u,rfl⟩)
      rw [← q,L2.inner_def]
      exact integral_congr_ae ((u.lp t p).coeFn_toLp.mono fun x hx => by
        change w x * rootTest f u.g t x = ⟪w x,((u.lp t p).toLp _) x⟫
        rw [Real.inner_apply,hx,mul_comm]))
  change w = 0
  apply Lp.ext
  filter_upwards [y,Lp.coeFn_zero ℝ 2 (volume : Measure (Config n))] with x hx hz
  exact (hx (p.tensor t.2 x)).trans hz.symm

theorem enumerate {ι : Type} [Countable ι] :
    ∃ (m : ℕ → ℕ) (a : ∀ i, Fin (m i) → ι), (∀ i, Function.Injective (a i)) ∧
      ∀ x, ∀ᶠ i in atTop, x ∈ range (a i) := by
  classical
  obtain ⟨f,h⟩ := Countable.exists_injective_nat ι
  let S (i : ℕ) := f ⁻¹' Iic i
  have k (i) : (S i).Finite := (finite_Iic i).preimage h.injOn
  let (i : ℕ) : Fintype (S i) := (k i).fintype
  let e (i) := (Fintype.equivFin (S i)).symm
  refine ⟨_,fun i j => (e i j).val,fun i => Subtype.val_injective.comp (e i).injective,fun x => ?_⟩
  filter_upwards [eventually_ge_atTop (f x)] with i hi
  exact ⟨(e i).symm ⟨x,hi⟩,by simp⟩

end KacLandau.Hierarchy.Bridge
end
