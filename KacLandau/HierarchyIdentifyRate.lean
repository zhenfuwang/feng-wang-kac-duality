import KacLandau.HierarchyIdentifyRow
import KacLandau.HierarchyIdentifyPass
import KacLandau.HierarchyIdentifyConvergence

/-! # The spatial rate from the projected adjoint -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

def Symmetric (f : Curve) (T : ℝ) (v : Levels) :=
  ∀ n, ∀ᵐ t ∂times T, ∀ ρ : Perm n, (v n t ∘ fun x => x ∘ ρ) =ᵐ[law n (f t).prob] v n t

def productRate (γ : ℝ) (f : Curve) (a : ScalarField) (g : Factors (n+1)) (v : Levels) (t : ℝ) :=
  Physical.functional γ f a v n t (quotient (f t) g) -
    localRate γ (f t) (product g).val (v (n+1) t)

theorem Row.identify {U : ℝ → Config R → ℝ} {G : Rows.Fields R}
    (r : Row γ t f a g e S p q U) (h : Positive f a)
    (i : ∀ n, Approx (law n (f t).prob) (v n t) (fun j => truncate v j n t))
    (l : ∀ k u, MemLp (fun x => lift f (G k u) (t,x)) 2 volume)
    (y : ∀ j, Bridge.slice f G (truncate v j) t =
      Rows.onSlice f (Rows.adjoint γ f a p q U) (truncate v j) t) :
    Bridge.source f G p q S v t = productRate γ f a g v t := by
  obtain ⟨_,_,c⟩ := r.nice
  have s := r.ref.spatial r.pos
  have b := (i (n+1)).diagonal h r.pos s (product_smooth _ r.prof) (prod_compact r.compact)
  have a := (i (n+1)).ordered (i (n+1+2)) c s r.density r.prof r.compact
  refine tendsto_nhds_unique (projected p q S i l) ((a.sub b).congr fun j => ?_)
  simp only [Bridge.source,Bridge.row,y]
  exact (r.rate h (trunc_slice (i _).meas j) (trunc_slice (i _).meas j)).symm

theorem kind_countable (R : ℕ) : Countable (Rows.Kind R) := by
  let e : (Fin R × Fin R) ⊕ Bool → Rows.Kind R
    | .inl x => .edge x.1 x.2
    | .inr true => .score
    | .inr false => .kernel
  have h : Function.Surjective e := by
    rintro (⟨i,j⟩|_|_)
    · exact ⟨.inl (i,j),rfl⟩
    · exact ⟨.inr false,rfl⟩
    exact ⟨.inr true,rfl⟩
  exact h.countable

theorem patch_rate {Z : ℝ → ℝ} (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r)) (sym : Symmetric f T v)
    (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (rate : PatchRate γ δ T f a g v Z) :
    ∀ᵐ t ∂times T, t ∈ Icc δ T → Z t = productRate γ f a g v t := by
  obtain ⟨R,p,q,S,U,G,card,pr,hp,hq,ne,smooth,eq,ad,red,rfl⟩ := rate
  let _ := kind_countable R
  have le : n+1 ≤ R := card ▸ (show S.card ≤ R by simpa using Finset.card_le_univ S)
  let e := Fin.castLE le
  have lab : S = Finset.univ.image e := by rw [pr,prefixSet,dite_eq_left le]
  have labels : LabelsAt e S p q := by
    rw [lab] at hp hq
    exact ⟨lab,Fin.castLE_injective le,
      fun j => ne_of_mem_of_not_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hp,
      fun j => ne_of_mem_of_not_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hq,ne⟩
  have ts (j) : Rows.Slices T (truncate v j) :=
    fun i => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => trunc_slice ((me i).at_time ht.1) j
  have aux : ∀ᵐ t ∂times T, ∀ k u, MemLp (fun x => lift f (G k u) (t,x)) 2 volume :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun u => (ad k u).slices
  have row : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i,
      Integrable (Rows.adjoint γ f a p q U (.edge (e i) p) t) (law R (f t).prob) :=
    ae_all_iff.mpr fun i => (Rows.adjoint_test h info mom tp ne smooth _).int
  have z := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  obtain ⟨_,_,_,_,nice⟩ := rates h info mom tp
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at row z nice
  have pos := positive_reference h mom
  filter_upwards [ae_all_iff.mpr sp,ae_all_iff.mpr sym,aux,row,z,nice,
    ae_all_iff.mpr (fun j => red _ (ts j))] with t i s l b ht c j patch
  have D : Row γ t f a g e S p q U := ⟨labels,h.reference mom,ht.1,pos.pos _ ht.1,m,k,
    test_prefix le (pos.pos _ ht.1) (by rw [← pr]; exact eq _ patch _),
    smooth.smooth _ ht.1,b,_,_,c⟩
  exact D.identify pos (fun u => trunc_approx ((me u).at_time ht.1) (i u) (s u)) l j

end KacLandau.Hierarchy.Exchange.Identify
end
