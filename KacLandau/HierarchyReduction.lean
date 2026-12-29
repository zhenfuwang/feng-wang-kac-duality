import KacLandau.HierarchySwap

/-! # Integrable collision tests with square-integrable projections

In the Coulomb case the whole test need not be in L². The correct test
depends on which endpoints the cumulant retains. The integral on the
original space is recovered before taking any limit. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Rows
open Compactness Scaling
variable {T : ℝ} {f : Curve} {a : ScalarField} {R : ℕ} {i j : Fin R}
  {J K : ℝ → Config R → ℝ}

def Reduces (f : Curve) (T : ℝ) (J : ℝ → Config R → ℝ) :=
  ∀ u : Labels R, ∃ G : ℝ → Config u.card → ℝ, Square f T G ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ w : Config u.card → ℝ, SymmetricSlice w →
      (∫ x, w x * G t x ∂law u.card (f t).prob) =
        ∫ x, w (x ∘ slot u) * J t x ∂law R (f t).prob

theorem Square.reduces (b : Square f T J) (h : Regular f a) : Reduces f T J :=
  fun u => ⟨_,b.avg h u,b.spatial.mono fun _ ht _ hw => hw.project (ht.integrable (by norm_num))⟩

theorem reduces_major (h : Regular f a) (d : i ≠ j) (m : Joint J)
    {C D : ℝ} (cn : 0 ≤ C) (dn : 0 ≤ D)
    (bd : ∀ t, 0 < t → ∀ x, |J t x| ≤ C * major (x i) (x j))
    (sb : ∀ t, 0 < t → ∀ x, (sym i j (J t) x)^2 ≤ D * major (x i) (x j)) :
    Reduces f T J := by
  obtain ⟨M,_,b⟩ := h.cap
  have l (t : ℝ) (ht : 0 < t) : Integrable (J t) (law R (f t).prob) :=
    ((major_pair (h.rap.at_time ht) (b _ ht.le) d).1.const_mul C).mono'
      (m.at_time ht).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (bd t ht x))
  intro u
  by_cases hj : j ∈ u
  · by_cases hi : i ∈ u
    · have y : Joint (fun t => sym i j (J t)) := by
        unfold Joint at *
        have z := (mp_block (f 0).prob (Equiv.swap i j).injective).measurable
        exact (m.add (m.comp (measurable_fst.prodMk (z.comp measurable_snd)))).div_const _
      have c := square_major (T := T) h d y dn sb
      refine ⟨_,c.avg h u,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc,c.spatial] with t ht ct w hw
      exact (hw.project (ct.integrable (by norm_num))).trans (hw.sym (l t ht.1) hi hj)
    have y := average_major (T := T) h d.symm u hi m cn
      (fun t ht x => by rw [major_symm]; exact bd t ht x)
    exact ⟨_,y,(ae_restrict_mem measurableSet_Ioc).mono fun t ht _ hw => hw.project (l t ht.1)⟩
  exact ⟨_,average_major h d u hj m cn bd,
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht _ hw => hw.project (l t ht.1)⟩

def Slices (T : ℝ) (v : Levels) : Prop :=
  ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), SymmetricSlice (v n t)

theorem reduced_table (h : Regular f a) {J : Weights R} (r : ∀ k, Reduces f T (J k)) :
    ∃ G : Fields R, Admissible f T G ∧ ∀ v, Slices T v →
      table f T G v = spatialTable f T J v := by
  choose G y z using fun k u => r k u
  refine ⟨G,fun k u => (y k u).mixed h,fun v m => ?_⟩
  funext k u
  unfold table spatialTable
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact integral_congr_ae ((z k u).and (m u.card) |>.mono fun t ht => ht.1 _ ht.2)

theorem reduced_terms {p q : Fin R} {s : Labels R} {Φ : Family} {σ : ℕ → ℕ} {v : Levels}
    (h : Regular f a) (hp : p ∉ s) (hq : q ∉ s) (d : p ≠ q)
    (w : TestsLimit f T Φ σ v) (sv : Slices T v) (m : ∀ N, Slices T (unscaled f Φ N))
    {J : Weights R} (j : ∀ k, Reduces f T (J k)) (l : Term) :
    Tendsto (fun b => rescale s.card (σ b)
      (termsOf p q s (spatialTable f T J (unscaled f Φ (σ b)))) l) atTop
        (𝓝 (termsOf p q s (spatialTable f T J v) l)) := by
  obtain ⟨G,g,e⟩ := reduced_table h j
  have r := term_limit hp hq d w g l
  simp_rw [e v sv,e _ (m _)] at r
  exact r

end KacLandau.Hierarchy.Rows
end
