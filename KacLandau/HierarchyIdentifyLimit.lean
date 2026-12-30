import KacLandau.HierarchyIdentifyZeroth

/-! # All levels of one extracted hierarchy, including its scalar terminal value -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}


theorem scalar_ramps {g₀ : Factors 0} {B : ℝ} (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (me : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) (sym : Symmetric f T v)
    (e : ZeroTrace γ T f a v g₀ B) :
    Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) B := by
  obtain ⟨Z,rate,y,_⟩ := e.equation
  have eq := scalar_identification h info mom tp sp me sym rate
  have lj : IntervalIntegrable Z volume 0 T := by
    obtain ⟨R,p,q,S,U,G,_,_,_,_,_,_,_,ad,_,rfl⟩ := rate
    exact Bridge.source_time ad (fun n => ⟨_,cap n⟩) p q S tp
  have ry : (fun t => v 0 t 0) =ᵐ[times T] Trace.version T B Z := by
    refine EventuallyEq.trans (ae_of_all _ fun t => ?_) y
    rw [Trace.productPair,show v 0 t = fun _ => v 0 t 0 from
      funext fun x => by rw [Subsingleton.elim x (0:Config 0)]]
    simp
  intro s hs
  have t := Trace.version_ramps B lj s hs
  have sub : Ioc s T ⊆ Icc 0 T := (Ioc_subset_Ioc hs.1.le le_rfl).trans Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hs.2.le,intervalIntegral.integral_of_le hs.2.le] at t ⊢
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub ry),t]
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset sub eq).mono
    fun t ht => congrArg ((t-s)*·) ht)

theorem uniform (sp : Rows.Spatial f T v)
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) : Physical.Uniform f T v A := by
  intro n
  filter_upwards [sp n,(cap n).bound] with t i b
  exact ⟨i,(lift_mass f _ _).ge.trans b⟩

open Duality
variable {φ : Velocity → ℝ} {B : ℝ}

/-- The same extracted levels satisfy the physical weak equation and the scalar relation.
The concentration estimate and uniqueness have not been used at this stage. -/
theorem extracted (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    ∃ W : ∀ N, ℝ → Test (Config N), IsDual γ T (observable k c bp bd) W ∧
      (∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) (B^k)) ∧
      ∀ ρ : ℕ → ℕ, StrictMono ρ → ∃ (θ : ℕ → ℕ) (v : Levels),
        StrictMono θ ∧ TestsLimit f T (physical k B W) (ρ ∘ θ) v ∧
        Rows.Spatial f T v ∧ (∀ n, Rows.Joint (v n)) ∧
        (∀ n, Cap (times T) volume (lift f (v n)) (B^k)) ∧ Symmetric f T v ∧
        Physical.Uniform f T v (B^k) ∧ Physical.Distributional γ T f a v ∧
        Trace.Ramps T (fun t => v 0 t 0) (zerothRate γ f a v) ((∫ x, φ x ∂(f T).prob)^k) ∧
        ∀ n, 0 < n → LocalLimit γ T f a v n := by
  have reg := (h.reference mom).toRegular
  obtain ⟨W,y,_,fc⟩ := dual_cap reg h.lower h.upper T k c bp bd
  refine ⟨W,y,fc,fun ρ hm => ?_⟩
  obtain ⟨θ,v,mono,sp,me,cap,d⟩ := joint_extraction reg
    (fun n i => Compactness.scaled f (physical k B W) n (ρ i)) (fun n i => fc n (ρ i))
  have w : TestsLimit f T (physical k B W) (ρ ∘ θ) v := d
  have s : PatchIdentity γ f a W k B := spatial_identity
  have b : bounded f T v := fun n => ⟨_,cap n⟩
  have o := s.zero_trace h info mom tp c bp bd y (hm.comp mono) w b fc
  have sym : Symmetric f T v := symmetric (positive_reference h mom) bp y w cap
  have loc : ∀ j, 0 < j → LocalLimit γ T f a v j := s.local_limit h info mom tp c bp bd y (hm.comp mono) w b fc
  exact ⟨θ,v,mono,w,sp,me,cap,sym,uniform sp cap,identified h info mom tp sp me cap sym loc,
    scalar_ramps h info mom tp sp me cap sym (o (fun i => Fin.elim0 i)),loc⟩

end KacLandau.Hierarchy.Exchange.Identify
end
