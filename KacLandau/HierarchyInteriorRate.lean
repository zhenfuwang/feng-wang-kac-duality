import KacLandau.HierarchyInteriorTests
import KacLandau.HierarchyInteriorRamp

/-! # A common rate for all ramps ending at a fixed intermediate time -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}

theorem PatchIdentity.interior (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < τ) (leT : τ ≤ T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f τ (physical k B W) σ v)
    (b : bounded f τ v)
    (cap : ∀ m N, Cap (times τ) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hp : p ∉ S) (hq : q ∉ S) (ne : p ≠ q) (eq : S = prefixSet S.card R)
    (hn : 0 < S.card) (g : Factors S.card) (m : ∀ i, Profile (g i).val)
    (dp : 0 < δ) (dt : δ < τ) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor S.card x) :
    ∃ Z, PatchRate γ δ τ f a g v Z ∧ IntervalIntegrable Z volume 0 τ ∧
      ∀ s ∈ Ioo δ τ, Tendsto (fun j => Scaling.weight (σ j) S.card * (2 * B^k *
        testedCumulant (extend g (f τ) (σ j)) (W (σ j)) f (prefixSet S.card (σ j)) τ)) atTop
        (𝓝 (((∫ t in s..τ, Trace.productPair v g t) + ∫ t in s..τ, (t-s)*Z t) / (τ-s))) := by
  have ref := h.reference moment
  have reg := ref.toRegular
  have le : S.card ≤ R := by simpa using Finset.card_le_univ S
  obtain ⟨U,u,_,test⟩ := patch reg g m dp dt lp lower le
  obtain ⟨D,dom⟩ := patch_domination g m lp lower
  let J := Rows.adjoint γ f a p q U
  have r : ∀ i, PairTest f τ (J i) := adjoint_test h info moment z ne u
  obtain ⟨G,ad,red⟩ := projected_slices reg r
  let V := unscaled f (physical k B W)
  let X (N) := contractions f J p q S (V N)
  have sl : ∀ N, Slices τ (V N) := by
    intro N n
    refine ae_of_all _ fun t => Rows.projected_slice (f t).prob (g := signed k B (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ n
    intro ρ x
    unfold signed
    rw [(dual N).1]
  refine ⟨source f G p q S v,
    ⟨R,p,q,S,U,G,rfl,eq,hp,hq,ne,u,?_,ad,red,rfl⟩,source_time ad b p q S z,fun s hs => ?_⟩
  · intro t ht P x
    have y := test t ht P x
    rwa [← eq] at y
  have ps : s ∈ Ioo 0 τ := ⟨dp.trans hs.1,hs.2⟩
  obtain ⟨H,l,e⟩ := ramp_convergence hp hq ne ps w b cap ad
  refine intermediate_ramp reg h.lower h.upper c bp bd dual leT hn growth w g m ps
    (fun t ht => dom t ⟨(hs.1.trans ht.1).le,ht.2⟩) (f τ) (reg.profile z) X
    (source f G p q S v) ?_ ?_ H ?_ e
  · intro N i
    have y := bounded_unscaled (Φ := physical k B W) (fun n => cap n N)
    have j := (time_integrable reg r z.le y (sl N) p q S i).2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
      (j.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ps.1.le)))
  · filter_upwards [eventually_ge_atTop R] with N hN t ht
    apply split ref h.lower h.upper (ps.1.trans ht.1) bp hp hq ne eq hN
      ((dual N).1 t) g (f τ) m (reg.profile z) U u
    intro x
    have y := test t ⟨(hs.1.trans ht.1).le,ht.2.le⟩ (f τ) x
    rwa [← eq] at y
  intro i
  refine (l i).congr fun j => ?_
  rw [ramp_eq ps (red (V (σ j)) (sl (σ j)))]

end KacLandau.Hierarchy.Bridge
end
