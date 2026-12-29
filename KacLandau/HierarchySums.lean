import KacLandau.HierarchyReduction

/-! # Linear combinations of projected tests -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Rows

variable {T : ℝ} {f : Curve} {a : ScalarField} {R : ℕ}
    {J K : ℝ → Config R → ℝ}

theorem Square.add (h : Regular f a) (r : Square f T J) (s : Square f T K) :
    Square f T (fun t x => J t x + K t x) := by
  have y := r.meas
  have z := s.meas
  unfold Joint at y z
  refine square_of_bound h (y.add z) ((r.spatial.and s.spatial).mono fun _ ht =>
    ht.1.add ht.2) ((r.time.fun_add s.time).const_mul 2) ?_
  filter_upwards [r.spatial,s.spatial] with t ht st
  rw [← integral_add ht.integrable_sq st.integrable_sq,← integral_const_mul]
  exact integral_mono (ht.add st).integrable_sq
    ((ht.integrable_sq.fun_add st.integrable_sq).const_mul _) (fun x => sq_pair _ _)

structure PairTest (f : Curve) (T : ℝ) (J : ℝ → Config R → ℝ) : Prop where
  int : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (J t) (law R (f t).prob)
  reduces : Reduces f T J

theorem Square.test (b : Square f T J) (h : Regular f a) : PairTest f T J :=
  ⟨b.spatial.mono fun _ ht => ht.integrable (by norm_num),b.reduces h⟩

theorem PairTest.add (h : Regular f a) (r : PairTest f T J) (s : PairTest f T K) :
    PairTest f T (fun t x => J t x + K t x) := by
  refine ⟨(r.int.and s.int).mono fun _ ht => ht.1.add ht.2,fun u => ?_⟩
  obtain ⟨U,b,c⟩ := r.reduces u
  obtain ⟨V,d,e⟩ := s.reduces u
  refine ⟨_,b.add h d,?_⟩
  filter_upwards [c,e,b.spatial,d.spatial,r.int,s.int] with t ct et bt dt rt st w hw
  have m : MemLp w 2 (law u.card (f t).prob) := by
    obtain ⟨A,z⟩ := hw.bound
    exact MemLp.of_bound hw.meas.aestronglyMeasurable A (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).le.trans (z _))
  simp only [mul_add]
  erw [integral_add (m.integrable_mul bt) (m.integrable_mul dt),
    integral_add (hw.pair rt) (hw.pair st),ct w hw,et w hw]

theorem PairTest.sum (h : Regular f a) {ι : Type*} (s : Finset ι)
    {U : ι → ℝ → Config R → ℝ} (k : ∀ i, PairTest f T (U i)) :
    PairTest f T (fun t x => ∑ i ∈ s, U i t x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Square.test ⟨measurable_const,ae_of_all _ fun _ => MemLp.zero,by simp⟩ h
  | @insert i s nm ih =>
    simp only [Finset.sum_insert nm]
    exact (k i).add h ih

end KacLandau.Hierarchy.Rows
end
