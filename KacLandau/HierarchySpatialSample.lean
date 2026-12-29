import KacLandau.HierarchyLocalEquation
import KacLandau.Marginal

/-! # Relabelling the tested marginals of Lemma 4.2

Only a fixed set of R slots is visible. The injection into N particles
can be changed freely for symmetric observables. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

def pad (e : Fin R → Fin N) (x : Config R) : Config N :=
  Function.extend e x 0

theorem pad_apply (he : Function.Injective e) (x : Config R) (i : Fin R) :
    pad e x (e i) = x i := he.extend_apply _ _ _

theorem pad_meas (e : Fin R → Fin N) : Measurable (pad e) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : ∃ i, e i = j
  · simp only [pad,Function.extend,h,↓reduceDIte]
    exact measurable_pi_apply _
  simp only [pad,Function.extend,h,↓reduceDIte]
  exact measurable_const

def view (P : PDF Velocity) (W : Test (Config N)) (e : Fin R → Fin N)
    (u : Labels R) : Test (Config R) where
  val x := marginal P.prob W.val (u.image e) (pad e x)
  meas := (marginal_meas _ W.meas _).comp (pad_meas e)
  bound x := by
    refine ⟨integral_nonneg fun _ => W.nonneg _, le_trans (le_abs_self _) ?_⟩
    exact marginal_bound _ W.meas (fun y => (Real.norm_eq_abs _).symm.le.trans (W.norm_le y)) _ _

theorem view_congr (he : Function.Injective e) {x y : Config R}
    (h : ∀ i ∈ u, x i = y i) :
    view P W e u x = view P W e u y := by
  have r (z) : splice (u.image e) (pad e x) z = splice (u.image e) (pad e y) z := by
    funext j
    unfold splice
    split
    · rename_i l
      obtain ⟨k,hk,rfl⟩ := mem_image.mp l
      rw [pad_apply he,pad_apply he,h k hk]
    rfl
  simp only [view,marginal,r]

theorem view_comp (he : Function.Injective e) (x : Config N) :
    view P W e u (x ∘ e) = marginal P.prob W.val (u.image e) x := by
  have r (z) : splice (u.image e) (pad e (x ∘ e)) z = splice (u.image e) x z := by
    funext j
    unfold splice
    split
    · rename_i l
      obtain ⟨k,_,rfl⟩ := mem_image.mp l
      rw [pad_apply he]
      rfl
    rfl
  simp only [view,marginal,r]

theorem view_change (he : Function.Injective e) {b : Fin R → Fin N}
    (hb : Function.Injective b) (sym : ∀ (σ : Perm N) x, W (x ∘ σ) = W x) :
    view P W e u = view P W b u := by
  obtain ⟨σ,z⟩ := perm_extends he hb
  have h (x : Config R) : view P W e u x = view P W b u x := by
    have r (y : Config N) : splice (u.image e) (pad e x) (y ∘ σ) =
        splice (u.image b) (pad b x) y ∘ σ := by
      funext k
      have l : σ k ∈ u.image b ↔ k ∈ u.image e := by
        rw [← show σ ∘ e = b from funext z,← image_image,σ.injective.mem_finset_image]
      simp only [Function.comp_apply,splice,l]
      split
      · rename_i m
        obtain ⟨i,_,rfl⟩ := mem_image.mp m
        rw [z,pad_apply he,pad_apply hb]
      rfl
    have m : Measurable (fun y => W (splice (u.image e) (pad e x) y)) :=
      (W.meas.comp (mp_splice P.prob (u.image e)).measurable).comp measurable_prodMk_left
    change (∫ y, W (splice (u.image e) (pad e x) y) ∂law N P.prob) = _
    rw [← int_mp (mp_block P.prob σ.injective) m]
    simp only [r,sym]
    rfl
  cases l : view P W e u with
  | mk v m h₁ =>
    cases k : view P W b u with
    | mk w a h₂ =>
      rw [l,k] at h
      cases (show v = w from funext h)
      rfl

theorem mp_select (he : Function.Injective e) (h : ∀ i, H (e i) = G i) :
    MeasurePreserving (fun x : Config N => x ∘ e) (product H).prob (product G).prob := by
  classical
  rw [product_law,product_law]
  let p (i : Fin N) := i ∈ Set.range e
  let : Fintype (Subtype p) := Subtype.fintype p
  let b : Fin R ≃ Subtype p := Equiv.ofInjective e he
  let V (i : Fin N) := (H i).prob
  have m := measurePreserving_piEquivPiSubtypeProd V p
  have d := (measurePreserving_piCongrLeft (fun i : Subtype p => V i) b).symm
  have v : (fun i => V (b i)) = fun i => (G i).prob :=
    funext fun i => congrArg PDF.prob (h i)
  rw [← v]
  exact d.comp (measurePreserving_fst.comp m)

theorem mp_mix (H : Factors N) (P : PDF Velocity) (s : Labels N) :
    MeasurePreserving (fun z : Config N × Config N => splice s z.1 z.2)
      ((product H).prob.prod (law N P.prob)) (product (mix H s P)).prob := by
  rw [product_law, product_law]
  let r (i : Fin N) (z : Velocity × Velocity) := if i ∈ s then z.1 else z.2
  have v (i) : MeasurePreserving (r i) ((H i).prob.prod P.prob) (mix H s P i).prob := by
    by_cases h : i ∈ s
    · simpa only [r, mix, h, ↓reduceIte] using
        (measurePreserving_fst (μ := (H i).prob) (ν := P.prob))
    · simpa only [r, mix, h, ↓reduceIte] using
        (measurePreserving_snd (μ := (H i).prob) (ν := P.prob))
  exact (measurePreserving_pi _ _ v).comp
    (measurePreserving_arrowProdEquivProdArrow Velocity Velocity (Fin N)
      (fun i => (H i).prob) (fun _ => P.prob)).symm

def draw (e : Fin R → Fin N) (u : Labels R) (x : Config R) (y : Config N) :=
  splice (u.image e) (pad e x) y

theorem drawn (he : Function.Injective e) (hi : i ∈ u) (x : Config R) (y : Config N) :
    draw e u x y (e i) = x i := by
  rw [draw,splice,ite_eq_left (mem_image_of_mem e hi),pad_apply he]

theorem mp_draw (he : Function.Injective e) (h : ∀ i ∈ u, H (e i) = G i) (P : PDF Velocity) :
    MeasurePreserving (fun z : Config R × Config N => draw e u z.1 z.2)
      ((product G).prob.prod (law N P.prob)) (product (mix H (u.image e) P)).prob := by
  let D := Function.extend e G H
  have a : ∀ i, D (e i) = G i := fun i => he.extend_apply _ _ i
  have b : mix H (u.image e) P = mix D (u.image e) P := by
    funext j
    unfold mix
    split
    · rename_i m
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      rw [a,h _ hi]
    rfl
  rw [b]
  have m := (mp_select he a).prod (MeasurePreserving.id (law N P.prob))
  let Y (z : Config R × Config N) := draw e u z.1 z.2
  have d : Measurable Y := (mp_splice P.prob (u.image e)).measurable.comp
    (((pad_meas e).comp measurable_fst).prodMk measurable_snd)
  refine ⟨d,?_⟩
  rw [← m.map_eq,Measure.map_map d m.measurable]
  have k : (Y ∘ Prod.map (fun x : Config N => x ∘ e) id) =
      fun z : Config N × Config N => splice (u.image e) z.1 z.2 := by
    funext z j
    simp only [Y,Function.comp_apply,Prod.map_fst,Prod.map_snd,id,draw,splice]
    split
    · rename_i l
      obtain ⟨i,_,rfl⟩ := mem_image.mp l
      rw [pad_apply he]
      rfl
    rfl
  rw [k]
  exact (mp_mix D P _).map_eq

theorem transport (he : Function.Injective e) (h : ∀ i ∈ u, H (e i) = G i)
    {V : Config N → ℝ} {w : Config R → Config N → ℝ}
    (m : Integrable V (product (mix H (u.image e) P)).prob)
    (b : ∀ x y, V (draw e u x y) = w x y)
    (l : Config R → ℝ) (r : ∀ x, (∫ y, w x y ∂law N P.prob) = l x) :
    (∫ z, V z ∂(product (mix H (u.image e) P)).prob) = ∫ x, l x ∂(product G).prob := by
  have d := mp_draw he h P
  have j := d.integrable_comp_of_integrable m
  simp only [Function.comp_def] at j
  rw [← mp_int d m,integral_prod _ j]
  simp only [b,r]

end KacLandau.Hierarchy.SpatialRows
end
