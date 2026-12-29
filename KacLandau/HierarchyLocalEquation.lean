import KacLandau.HierarchyIntegralTrace

/-! # Recovering the terminal value from the spatial finite equation

Only local tests dominated by the tensor on a final interval are used.
No lower bound near initial time is involved. The only finite equation
input is the algebraic split with the spatial adjoint in the same
variables as the test. This input makes no limit or time-integrability
assertion. -/

noncomputable section
open MeasureTheory Filter Set
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows

variable {T γ M B A : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

def LocalSplit (γ T : ℝ) (f : Curve) (a : ScalarField) (W : ∀ N, ℝ → Test (Config N))
    (k : ℕ) (B : ℝ) (n : ℕ) :=
  ∃ (R : ℕ) (p q : Fin R) (S : Labels R), S.card = n ∧ p ∉ S ∧ q ∉ S ∧ p ≠ q ∧
    ∀ g : Factors S.card, (∀ i, Profile (g i).val) → (∀ i, HasCompactSupport (g i).val) →
    ∀ {δ L : ℝ}, 0 ≤ δ → δ < T →
    (∀ t ∈ Icc δ T, ∀ x, product g x ≤ L * (f t).tensor S.card x) →
    ∃ (P : PDF Velocity) (U : ℝ → Config R → ℝ), Profile P.val ∧ SmoothTest U ∧
    ∀ s ∈ Ioo δ T, ∀ᶠ N in atTop, ∀ t ∈ Ioo s T,
      Contractions γ (extend g P N) (W N) f a (prefixSet S.card N) t
        (unnormalize k B (contractions f (Rows.adjoint γ f a p q U) p q S
          (unscaled f (physical k B W) N)) t)

theorem local_endpoint (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v) (sv : Slices T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (u : Trace.Integrated γ T f a v) (hn : 0 < n) (fields : LocalSplit γ T f a W k B n) :
    v n T =ᵐ[law n (f T).prob] 0 := by
  obtain ⟨R,p,q,S,rfl,hp,hq,d,fields⟩ := fields
  have reg := (h.reference moment).toRegular
  apply endpoint_of_products z reg u
  intro g m compact δ L dp dt bound
  obtain ⟨P,U,j,smooth,repr⟩ := fields g m compact dp dt bound
  let Y := contractions f (Rows.adjoint γ f a p q U) p q S
  let X (N) := Y (unscaled f (physical k B W) N)
  let Z (t) := limiting S.card (Y v t)
  have sl : ∀ N, Slices T (unscaled f (physical k B W) N) := by
    intro N r
    refine ae_of_all _ fun t => Rows.projected_slice (f t).prob (g := signed k B (W N t))
      ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _) ?_ r
    intro ρ x
    unfold signed
    rw [(dual N).1]
  obtain ⟨i,l,r⟩ := endpoint_ramps h info moment z hp hq d smooth w b sv cap sl
  have e (s : ℝ) (hs : s ∈ Ico 0 T) :
      Computes s T Z (limiting S.card (Trace.ramp s T (Y v))) := by
    refine limiting_eval S.card (U := Y v) (fun j => ⟨?_,rfl⟩)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
      ((i j).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)))
  refine ending ?_ dp dt (u.product_cont reg z g dp bound) (e 0 ⟨le_rfl,z⟩).time
  intro s hs
  have ps : s ∈ Ioo 0 T := ⟨dp.trans_lt hs.1,hs.2⟩
  refine ramp_of_terms reg h.lower h.upper c bp bd dual hn growth w g m ps
    (fun t ht => bound t ⟨(hs.1.trans ht.1).le,ht.2⟩) P j X Z ?_ (repr _ hs)
    (Trace.ramp s T (Y v)) (r _ ps) (e s ⟨ps.1.le,ps.2⟩).eval.symm
  exact fun N j => (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le).mpr
    ((l N j).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ps.1.le)))

end KacLandau.Hierarchy.Bridge
end
