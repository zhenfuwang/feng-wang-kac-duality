import KacLandau.HierarchyZeroRate
import KacLandau.HierarchyPatchAverage

/-! # The absolutely continuous scalar correlation and its final value -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

open Trace

theorem initial_pair_integrable {n : ℕ} (h : Regular f a) (b : bounded f T v)
    {g : Factors n} (p : 0 < T) (d : ∀ t ∈ Ioc 0 T, ∀ x, product g x ≤ M * (f t).tensor n x) :
    IntervalIntegrable (productPair v g) volume 0 T := by
  obtain ⟨_,l⟩ := b n
  have i := (pairing l ((ratio_square h g d).mixed h)).1
  rw [← lift_pair] at i
  have sub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mpr
  refine (IntegrableOn.mono_set i sub).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Compactness.timePair,productPair,← PDF.prob_tensor,PDF.expect,PDF.expect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ratioTest,ht,↓reduceIte]
  rcases (((f t).tensor n).nonneg x).eq_or_lt with e|e
  · have r := d t ht x
    rw [← e,mul_zero] at r
    rw [← e,le_antisymm r ((product g).nonneg _),zero_mul,zero_mul]
  field_simp

structure ZeroTrace (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) (g : Factors 0)
    (value : ℝ) : Prop where
  equation : ∃ Z, PatchRate γ 0 T f a g v Z ∧
    productPair v g =ᵐ[times T] version T value Z ∧
    AbsolutelyContinuousOnInterval (version T value Z) 0 T ∧
    (∀ᵐ t : ℝ, t ∈ uIcc 0 T → HasDerivAt (version T value Z) (Z t) t) ∧
    version T value Z T = value
  terminal : Tendsto (productPair v g) (terminalFilter T) (𝓝 value)

theorem PatchIdentity.zero_trace (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (g : Factors 0) :
    ZeroTrace γ T f a v g ((∫ x, φ x ∂(f T).prob)^k) := by
  obtain ⟨Z,r,i,e⟩ := split.zero_ramps h info moment z c bp bd dual growth w b cap g
  have j := initial_pair_integrable (h.reference moment).toRegular b (g := g) z (M := 1)
    (by intros; simp [product,PDF.tensor])
  have y := e.recover z j i
  let d := (∫ x, φ x ∂(f T).prob)^k
  refine ⟨⟨Z,r,y,version_ac d i,version_deriv d i,version_end⟩,?_⟩
  have l := (version_ac d i).continuousOn
  rw [uIcc_of_le z.le] at l
  have u := (l _ (right_mem_Icc.mpr z.le)).tendsto
  rw [version_end] at u
  have lt : terminalFilter T ≤ 𝓝[Icc 0 T] T :=
    le_trans inf_le_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (near_terminal z)))
  exact (u.mono_left lt).congr' (y.symm.filter_mono (terminalFilter_le z))


end KacLandau.Hierarchy.Bridge
end
