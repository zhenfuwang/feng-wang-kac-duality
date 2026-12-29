import KacLandau.HierarchyRows

/-! # Projecting a test onto the active coordinates of a cumulant

Each term is first evaluated on a common configuration. Integrating out
the unused labels produces a test on the actual level. This is a
contraction on the weighted spatial L² space at each time. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Compactness Cluster
variable {R : ℕ} {ν : Measure Velocity} [IsProbabilityMeasure ν]

def slot (u : Labels R) (i : Fin u.card) : Fin R := (u.orderIsoOfFin rfl i).val

theorem slot_inj (u : Labels R) : Function.Injective (slot u) :=
  Subtype.val_injective.comp (u.orderIsoOfFin rfl).injective

def fill (u : Labels R) (x : Config u.card) (y : Config R) : Config R :=
  fun i => if hi : i ∈ u then x ((u.orderIsoOfFin rfl).symm ⟨i,hi⟩) else y i

theorem fill_meas (u : Labels R) :
    Measurable (fun z : Config u.card × Config R => fill u z.1 z.2) := by
  refine Measurable.of_eval fun i => ?_
  by_cases e : i ∈ u
  · simp only [fill,e,↓reduceDIte]
    fun_prop
  simp only [fill,e,↓reduceDIte]
  fun_prop

theorem fill_slot (u : Labels R) (x : Config u.card) (y : Config R) :
    fill u x y ∘ slot u = x := by
  funext i
  rw [Function.comp_apply,fill,dite_eq_left (show slot u i ∈ u from (u.orderIsoOfFin rfl i).property)]
  exact congrArg x ((u.orderIsoOfFin rfl).symm_apply_apply i)

theorem slot_fill (u : Labels R) (x y : Config R) :
    fill u (x ∘ slot u) y = splice u x y := by
  funext i
  by_cases e : i ∈ u <;> simp [slot,fill,splice,e]

theorem mp_fill (u : Labels R) :
    MeasurePreserving (fun z : Config u.card × Config R => fill u z.1 z.2)
      ((law u.card ν).prod (law R ν)) (law R ν) := by
  have h := (mp_block ν (slot_inj u)).prod (MeasurePreserving.id (law R ν))
  refine ⟨fill_meas u,?_⟩
  rw [← h.map_eq,Measure.map_map (fill_meas u) h.measurable]
  change Measure.map (fun z : Config R × Config R => fill u (z.1 ∘ slot u) z.2)
    ((law R ν).prod (law R ν)) = _
  simp_rw [slot_fill]
  exact (mp_splice ν u).map_eq

def project (ν : Measure Velocity) (u : Labels R) (J : Config R → ℝ) (x : Config u.card) :=
  ∫ y, J (fill u x y) ∂law R ν

theorem project_l2 (u : Labels R) {J : Config R → ℝ} (i : MemLp J 2 (law R ν)) :
    MemLp (project ν u J) 2 (law u.card ν) ∧
      (∫ x, project ν u J x ^ 2 ∂law u.card ν) ≤ ∫ x, J x ^ 2 ∂law R ν := by
  let Q (z : Config u.card × Config R) := J (fill u z.1 z.2)
  have a : Integrable Q ((law u.card ν).prod (law R ν)) :=
    (mp_fill u).integrable_comp_of_integrable (i.integrable (by norm_num))
  have b : Integrable (fun z => Q z ^ 2) ((law u.card ν).prod (law R ν)) :=
    (mp_fill u).integrable_comp_of_integrable i.integrable_sq
  have e : ∀ᵐ x ∂law u.card ν, project ν u J x ^ 2 ≤ ∫ y, Q (x,y) ^ 2 ∂law R ν := by
    filter_upwards [a.prod_right_ae,b.prod_right_ae] with x hx hy
    rw [← sq_abs,← Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
    exact abs_integral_le_integral_abs.trans (integral_abs_le_sqrt hx hy)
  have m : AEStronglyMeasurable (project ν u J) (law u.card ν) :=
    a.integral_prod_left.aestronglyMeasurable
  have j := b.integral_prod_left.mono_nonneg (m.aemeasurable.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) e
  refine ⟨(memLp_two_iff_integrable_sq m).mpr j,(integral_mono_ae j b.integral_prod_left e).trans_eq ?_⟩
  rw [← integral_prod _ b]
  exact mp_int (mp_fill u) i.integrable_sq

theorem project_pair (u : Labels R) {J : Config R → ℝ} (i : MemLp J 2 (law R ν))
    {w : Config u.card → ℝ} (j : MemLp w 2 (law u.card ν)) :
    (∫ x, w x * project ν u J x ∂law u.card ν) =
      ∫ x, w (x ∘ slot u) * J x ∂law R ν := by
  have b : Integrable (fun x => w (x ∘ slot u) * J x) (law R ν) :=
    (j.comp_measurePreserving (mp_block ν (slot_inj u))).integrable_mul i
  rw [← mp_int (mp_fill u) b]
  erw [integral_prod _ ((mp_fill u).integrable_comp_of_integrable b)]
  simp only [project,Function.comp_apply,fill_slot,integral_const_mul]

end KacLandau.Hierarchy.Rows
end
