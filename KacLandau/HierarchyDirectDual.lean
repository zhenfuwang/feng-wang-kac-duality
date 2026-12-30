import KacLandau.HierarchyDirectEndpoint

/-! # Closing the order-zero equation using the fourteen limits -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {W : ∀ N, ℝ → Test (Config N)}

theorem marginal {F : Ensemble} (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (z : 0 < T)
    (k : ℕ) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B) :
    Tendsto (fun N => (∫ y, ∏ i, φ (y i) ∂((F N T).marginal (f T) k).prob)) atTop
      (𝓝 ((∫ x, φ x ∂(f T).prob)^k)) := by
  obtain ⟨W,dual,cap,_,l⟩ := fourteen h info moment z k c bp bd
  have split : PatchIdentity γ f a W k B := spatial_identity
  have ref := h.reference moment
  have reg := ref.toRegular
  let g : Factors 0 := fun i => Fin.elim0 i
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
      product (mix (Bridge.extend g P 2) S (f t)) x := by
    simp [U,S,mix,product,PDF.tensor]
  let J := Rows.adjoint γ f a p q U
  have r : ∀ i, PairTest f T (J i) := adjoint_test h info moment z ne u
  let V := unscaled f (physical k B W)
  let X (N) := contractions f J p q S (V N)
  have sl : ∀ N, Slices T (V N) := by
    intro N n
    refine ae_of_all _ fun t => Rows.projected_slice (f t).prob (g := signed k B (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ n
    intro ρ x
    unfold signed
    rw [(dual N).1]

  let D := fun N => termsOf p q S (spatialTable f T J (V N))
  have y := Scaling.tested_limit (N := id) tendsto_id 0 (u := D)
    (v := fun _ => 0) (l 2 p q S hp hq ne U u)
  simp [Scaling.weight,limiting] at y
  have w := y.const_sub ((∫ x, φ x ∂(f T).prob)^k)
  rw [sub_zero] at w
  apply w.congr'
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop k] with N hN nk
  have j := bounded_unscaled (Φ := physical k B W) (fun n => cap n N)
  have t := endpoint h sys info moment z c bp bd dual g X D
    (whole reg r z j (sl N) p q S) (by omega : 0 < N) nk (by
      intro t ht
      apply split ref h.lower h.upper ht.1 bp hp hq ne eq hN
        ((dual N).1 t) g (f T) m (reg.profile z) U u
      exact test t (f T))
  rw [← t,sub_sub_cancel]

end KacLandau.Hierarchy.Exchange.Identify
end
