import KacLandau.HierarchyZeroRamp

/-! # The order-zero rate with two unused slots -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}


theorem unit_test : SmoothTest (fun _ : ℝ => fun _ : Config 2 => (1 : ℝ)) := by
  refine SmoothTest.fixed ⟨contDiff_const,⟨1,fun _ => by simp⟩,⟨0,fun _ => by simp⟩,?_⟩
  have e : fderiv ℝ (fun _ : Config 2 => (1 : ℝ)) =
      fun _ => (0 : Config 2 →L[ℝ] ℝ) := by funext x; simp
  rw [e]
  refine ⟨0,fun x => ?_⟩
  rw [fderiv_const_apply]
  change ‖(0 : Config 2 →L[ℝ] Config 2 →L[ℝ] ℝ)‖ ≤ 0
  refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => ?_
  simp

theorem PatchIdentity.zero_ramps (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (g : Factors 0) :
    ∃ Z, PatchRate γ 0 T f a g v Z ∧ IntervalIntegrable Z volume 0 T ∧
      Trace.Ramps T (Trace.productPair v g) Z ((∫ x, φ x ∂(f T).prob)^k) := by
  have ref := h.reference moment
  have reg := ref.toRegular
  let S : Labels 2 := ∅
  let p : Fin 2 := 0
  let q : Fin 2 := 1
  have hp : p ∉ S := Finset.notMem_empty _
  have hq : q ∉ S := Finset.notMem_empty _
  have ne : p ≠ q := by decide
  have eq : S = prefixSet S.card 2 := (no_slots 2).symm
  let U := fun _ : ℝ => fun _ : Config 2 => (1 : ℝ)
  have u : SmoothTest U := unit_test
  have m : ∀ i, Profile (g i).val := fun i => Fin.elim0 i
  have test (t : ℝ) (P : PDF Velocity) (x) : U t x * (f t).tensor 2 x =
      product (mix (extend g P 2) S (f t)) x := by
    simp [U,S,mix,product,PDF.tensor]
  let J := Rows.adjoint γ f a p q U
  have r : ∀ i, PairTest f T (J i) := adjoint_test h info moment z ne u
  obtain ⟨G,ad,red⟩ := projected_slices reg r
  let V := unscaled f (physical k B W)
  let X (N) := contractions f J p q S (V N)
  have sl : ∀ N, Slices T (V N) := by
    intro N n
    refine ae_of_all _ fun t => Rows.projected_slice (f t).prob (g := signed k B (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ n
    intro ρ x
    unfold signed
    rw [(dual N).1]
  refine ⟨source f G p q S v,
    ⟨2,p,q,S,U,G,rfl,eq,hp,hq,ne,u,fun _ _ => test _,ad,red,rfl⟩,
    source_time ad b p q S z,fun s hs => ?_⟩
  have ps := hs
  obtain ⟨H,l,e⟩ := ramp_convergence hp hq ne ps w b cap ad
  refine zero_ramp reg h.lower h.upper c bp bd dual growth w g m ps (f T) (reg.profile z) X
    (source f G p q S v) ?_ ?_ H ?_ e
  · intro N i
    have y := bounded_unscaled (Φ := physical k B W) (fun n => cap n N)
    have j := (time_integrable reg r z.le y (sl N) p q S i).2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
      (j.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ps.1.le)))
  · filter_upwards [eventually_ge_atTop 2] with N hN t ht
    apply split ref h.lower h.upper (ps.1.trans ht.1) bp hp hq ne eq hN
      ((dual N).1 t) g (f T) m (reg.profile z) U u
    exact test t (f T)
  intro i
  refine (l i).congr fun j => ?_
  rw [ramp_eq ps (red (V (σ j)) (sl (σ j)))]
  rfl

end KacLandau.Hierarchy.Bridge
end
