import KacLandau.HierarchyBridgeLimit

/-!
# Local tests from the finite rows

For a positive reference density, compact spatial supports imply all
the required tail comparisons. No lower bound uniform as time tends to
zero is needed. The finite representation can use distinct test fields
for each spatial test, with the label set kept fixed as N tends to infinity.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Scaling

variable {R n k : ℕ} {s T γ B A : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {Φ : Family} {p q : Fin R} {S : Labels R}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem product_domination (h : Regular f a)
    (pos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < f t x)
    (g : Factors n) (m : ∀ i, Profile (g i).val)
    (c : ∀ i, HasCompactSupport (g i).val) (hs : s ∈ Ioo 0 T) :
    ∃ C : ℝ, ∀ t ∈ Ioc s T, ∀ x, product g x ≤ C * (f t).tensor n x := by
  let K : Set (Config n) := Set.univ.pi (fun i => tsupport (g i).val)
  have compact : IsCompact K := isCompact_univ_pi fun i => (c i).isCompact
  have p (t) (ht : t ∈ Icc s T) (x : Config n) : 0 < (f t).tensor n x  :=
    by rw [PDF.tensor_apply]; exact Finset.prod_pos fun i _ => pos _ ⟨hs.1.trans_le ht.1,ht.2⟩ (x i)
  have j : ContinuousOn (fun z : ℝ × Config n =>
      product g z.2 / (f z.1).tensor n z.2) (Icc s T ×ˢ K) := by
    intro z hz
    exact ((((product_smooth g m).continuous.comp continuous_snd).continuousAt).div
      (Trace.tensor_joint h (hs.1.trans_le hz.1.1) z.2) (p z.1 hz.1 z.2).ne').continuousWithinAt
  obtain ⟨C,b⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn j
  refine ⟨|C|,fun t ht x => ?_⟩
  have d := p t (Ioc_subset_Icc_self ht) x
  by_cases hx : x ∈ K
  · have q := b (t,x) ⟨Ioc_subset_Icc_self ht,hx⟩
    rw [Real.norm_eq_abs] at q
    exact (div_le_iff₀ d).mp ((le_abs_self _).trans (q.trans (le_abs_self _)))
  have z : product g x = 0 := by
    by_contra ne
    exact hx fun i _ => subset_tsupport _ (fun e =>
      ne (Finset.prod_eq_zero (Finset.mem_univ i) e))
  rw [z]
  exact mul_nonneg (abs_nonneg _) d.le

def FieldsFor (γ T : ℝ) (f : Curve) (a : ScalarField)
    (W : ∀ N, ℝ → Test (Config N)) (k : ℕ) (B : ℝ) (σ : ℕ → ℕ) (n : ℕ) :=
  ∃ (R : ℕ) (p q : Fin R) (S : Labels R), S.card = n ∧ p ∉ S ∧ q ∉ S ∧ p ≠ q ∧
    ∀ g : Factors S.card, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
      ∃ (P : PDF Velocity) (G : Rows.Fields R), Profile P.val ∧ Rows.Admissible f T G ∧
        RepresentsRows γ T f a G p q S W k B σ g P

theorem local_tests (h : Regular f a) (t : 0 < T)
    (pos : ∀ t ∈ Ioc 0 T, ∀ x, 0 < f t x)
    (bp : 0 < B) (hn : 0 < n) (growth : StrictMono σ)
    (w : TestsLimit f T (Trace.family k B W) σ v)
    (b : bounded f T v) (cap : ∀ m N, Cap (Trace.period T) volume
      (lift f (Compactness.scaled f (Trace.family k B W) m N)) A)
    (fields : FieldsFor γ T f a W k B σ n) :
    Trace.LocalTests γ T f a σ atTop (fun j => W (σ j)) B k n v := by
  obtain ⟨R,p,q,S,rfl,hp,hq,d,e⟩ := fields
  intro g m c _
  obtain ⟨P,G,j,ad,r⟩ := e g m c
  exact ⟨_,source_time ad b p q S t,signed_tests h bp hn hp hq d growth w b cap g m
    (fun _ => product_domination h pos g m c) P j ad r⟩

theorem projected_admissible (h : Regular f a) {J : Rows.Weights R}
    (j : ∀ i, Rows.Square f T (J i)) :
    Rows.Admissible f T (Rows.projectedFields f J) :=
  fun i u => ((j i).avg h u).mixed h

theorem projected_slice (f : Curve) (v : Levels) (J : Rows.Weights R) (t : ℝ)
    (i : ∀ k, MemLp (J k t) 2 (law R (f t).prob))
    (l : ∀ n, MemLp (v n t) 2 (law n (f t).prob)) :
    slice f (Rows.projectedFields f J) v t =
      fun k u => ∫ x, v u.card t (x ∘ Rows.slot u) * J k t x ∂law R (f t).prob := by
  funext k u
  exact Rows.project_pair u (i k) (l _)

end KacLandau.Hierarchy.Bridge
end
