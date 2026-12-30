import KacLandau.HierarchyIdentifyProduct

/-! # The scalar row, retaining the signed statistic at the terminal time -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {U : ℝ → Config R → ℝ} {G : Rows.Fields R} {g₀ : Factors 0}
    {Z : ℝ → ℝ}

theorem empty_rate (hp : p ≠ q)
    (eq : ∀ x, U t x = 1) (c : MemLp (directedKernel γ (f t) (a t)) 2
      ((f t).prob.prod (f t).prob))
    (s : Rows.SymmetricSlice (v 2 t)) :
    Scaling.limiting (∅ : Labels R).card
      (Rows.termsOf p q ∅ (table γ f a p q U v t)) = zerothRate γ f a v t := by
  let e : Fin 0 → Fin R := Fin.elim0
  have he : Function.Injective e := fun i => Fin.elim0 i
  have left : ∀ i, e i ≠ p := fun i => Fin.elim0 i
  have right : ∀ i, e i ≠ q := fun i => Fin.elim0 i
  have em : (∅ : Labels R) = Finset.univ.image e := by simp
  have j := bounded_mem s.meas s.bound (f t)
  obtain ⟨l,y⟩ := higher_flat (n := 0) c j
    (measurable_const (a := (1:ℝ))) ⟨1,fun x => by simp⟩
  have r : table γ f a p q U v t .kernel (insert p (insert q ∅)) =
      higherLevel (f t).prob (directedKernel γ (f t) (a t)) (fun _ : Config 0 => (1:ℝ))
        (v 2 t) := by
    rw [y,← mp_int (select_mp (f t) he left right hp) l]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Rows.adjoint,eq,upperVal,select]
    rw [higher_view s he left right hp em]
  simp only [Scaling.limiting,Rows.termsOf,Rows.shift,Rows.keep,Rows.two,down,Rows.one,
    Finset.card_empty,Finset.sum_empty,Nat.cast_zero,zero_add,one_mul,sub_zero,neg_zero,
    r,zerothRate,add_zero]

theorem scalar_identification (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r)) (sym : Symmetric f T v)
    (rate : PatchRate γ 0 T f a g₀ v Z) :
    Z =ᵐ[times T] zerothRate γ f a v := by
  obtain ⟨R,p,q,S,U,G,card,_,_,_,ne,_,eq,ad,red,rfl⟩ := rate
  rw [Finset.card_eq_zero] at card
  subst S
  let _ := kind_countable R
  have ts (j) : Rows.Slices T (truncate v j) :=
    fun i => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => trunc_slice ((me i).at_time ht.1) j
  have aux : ∀ᵐ t ∂times T, ∀ k u, MemLp (fun x => lift f (G k u) (t,x)) 2 volume :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun u => (ad k u).slices
  have z := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  have c := (interaction_control h info mom tp).2
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at z c
  have pos := positive_reference h mom
  filter_upwards [ae_all_iff.mpr sp,ae_all_iff.mpr sym,aux,z,c,
    ae_all_iff.mpr (fun j => red _ (ts j))] with t i s l ht b j
  have u (x) : U t x = 1 := by
    apply mul_right_cancel₀ (pos.tensor ht.1 x).ne'
    rw [eq t (Ioc_subset_Icc_self ht) (f t)]
    simp [product,mix,PDF.tensor]
  have approx (n) := trunc_approx ((me n).at_time ht.1) (i n) (s n)
  have y : Approx (measure (f t) 0) (upperVal (n := 0) (v 2 t))
      (fun k => upperVal (n := 0) (truncate v k 2 t)) :=
    (approx 2).comp (mp_insert_two (f t).prob 0)
  have l' : Tendsto (fun k => zerothRate γ f a (truncate v k) t) atTop
      (𝓝 (zerothRate γ f a v t)) := by
    have one : ∃ B, ∀ _ : Config 0, |(1:ℝ)| ≤ B := ⟨1,fun _ => by simp⟩
    have d := higher_flat (n := 0) b (approx 2).lp measurable_const one
    simp only [zerothRate,d.2,(higher_flat (n := 0) b ((approx 2).mem _) measurable_const one).2]
    exact (y.pair d.1).const_mul _
  refine tendsto_nhds_unique (projected p q ∅ approx l) (l'.congr fun k => ?_)
  simp only [Bridge.source,Bridge.row,j]
  exact (empty_rate ne u b (trunc_slice (approx 2).meas k)).symm

end KacLandau.Hierarchy.Exchange.Identify
end
