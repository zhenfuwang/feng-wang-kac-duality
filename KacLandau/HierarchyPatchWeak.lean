import KacLandau.HierarchyPatchRamps

/-! # Absolutely continuous product pairings and their distributional equation

The representative of the pairing is the tail integral of the projected
source. Time tests may reach the terminal time and may be nonzero there.
The equation holds on every subinterval, with both boundary terms.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Trace Compactness Duality
variable {T γ M B A δ L : ℝ} {f : Curve} {a : ScalarField} {n k : ℕ}
    {v : Levels} {φ : Velocity → ℝ} {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}
    {y Z : ℝ → ℝ}

structure WeakTrace (δ T : ℝ) (y Z : ℝ → ℝ) : Prop where
  positive : 0 < δ
  lt : δ < T
  rate : IntervalIntegrable Z volume 0 T
  integrable : IntervalIntegrable y volume δ T
  ramps : LocalRamps δ T y Z

namespace WeakTrace

theorem representative (e : WeakTrace δ T y Z) :
    y =ᵐ[volume.restrict (Icc δ T)] version T 0 Z :=
  e.ramps.recover e.positive e.lt e.integrable e.rate

theorem terminal_average (e : WeakTrace δ T y Z) :
    Tendsto (fun s => (∫ t in s..T, y t) / (T-s)) (𝓝[<] T) (𝓝 0) :=
  e.ramps.averages e.positive e.lt e.rate

theorem endpoint (e : WeakTrace δ T y Z) (c : ContinuousOn y (Icc δ T)) :
    y T = 0 :=
  ending e.ramps e.positive.le e.lt c e.rate

theorem regular (e : WeakTrace δ T y Z) :
    AbsolutelyContinuousOnInterval (version T 0 Z) δ T ∧ version T 0 Z T = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc δ T), HasDerivAt (version T 0 Z) (Z t) t := by
  have sub : Icc δ T ⊆ uIcc 0 T := by
    rw [uIcc_of_le (e.positive.trans e.lt).le]
    exact Icc_subset_Icc_left e.positive.le
  refine ⟨(version_ac _ e.rate).mono (by rwa [uIcc_of_le e.lt.le]),version_end,?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  exact (version_deriv 0 e.rate).mono fun _ ht it => ht (sub it)

theorem unique (e : WeakTrace δ T y Z) {Y : ℝ → ℝ}
    (c : ContinuousOn Y (Icc δ T)) (w : Y =ᵐ[volume.restrict (Icc δ T)] y) :
    EqOn Y (version T 0 Z) (Icc δ T) := by
  have k := e.regular.1.continuousOn
  rw [uIcc_of_le e.lt.le] at k
  exact Measure.eqOn_of_ae_eq (w.trans e.representative) c k
    (by rw [interior_Icc,closure_Ioo e.lt.ne])

theorem distribution {s r : ℝ} {η : ℝ → ℝ} (e : WeakTrace δ T y Z)
    (hs : s ∈ Icc δ T) (hr : r ∈ Icc δ T) (hη : AbsolutelyContinuousOnInterval η s r) :
    IntervalIntegrable (fun t => deriv η t * y t) volume s r ∧
    IntervalIntegrable (fun t => η t * Z t) volume s r ∧
    (∫ t in s..r, deriv η t * y t) + (∫ t in s..r, η t * Z t) =
      η r * version T 0 Z r - η s * version T 0 Z s := by
  have sub : uIcc s r ⊆ Icc δ T := by
    rw [← uIcc_of_le e.lt.le]
    exact uIcc_subset_uIcc (by rwa [uIcc_of_le e.lt.le]) (by rwa [uIcc_of_le e.lt.le])
  have k := e.regular.1.mono (show uIcc s r ⊆ uIcc δ T by rwa [uIcc_of_le e.lt.le])
  have m := Measure.restrict_mono_set volume (uIoc_subset_uIcc.trans sub)
  have q : (fun t => deriv η t * version T 0 Z t) =ᵐ[volume.restrict (uIoc s r)]
      fun t => deriv η t * y t := by
    filter_upwards [ae_mono m e.representative] with t ht
    rw [ht]
  have d : (fun t => η t * deriv (version T 0 Z) t) =ᵐ[volume.restrict (uIoc s r)]
      fun t => η t * Z t := by
    filter_upwards [ae_mono m e.regular.2.2] with t ht
    rw [ht.deriv]
  refine ⟨(hη.intervalIntegrable_deriv.mul_continuousOn k.continuousOn).congr_ae q,
    (k.intervalIntegrable_deriv.continuousOn_mul hη.continuousOn).congr_ae d,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict q,← intervalIntegral.integral_congr_ae_restrict d,
    hη.integral_mul_deriv_eq_deriv_mul k]
  ring

theorem up_to_terminal {η : ℝ → ℝ} (e : WeakTrace δ T y Z)
    (hη : AbsolutelyContinuousOnInterval η δ T) (start : η δ = 0) :
    (∫ t in δ..T, deriv η t * y t) + (∫ t in δ..T, η t * Z t) = 0 := by
  rw [(e.distribution (left_mem_Icc.mpr e.lt.le) (right_mem_Icc.mpr e.lt.le) hη).2.2,
    version_end,start,zero_mul,mul_zero,sub_zero]

end WeakTrace

theorem two_hidden (n : ℕ) :
    ∃ (R : ℕ) (p q : Fin R) (S : Labels R), S.card = n ∧ p ∉ S ∧ q ∉ S ∧ p ≠ q ∧
      S = prefixSet S.card R := by
  let S := prefixSet n (n+2)
  let p : Fin (n+2) := ⟨n,by omega⟩
  let q : Fin (n+2) := ⟨n+1,by omega⟩
  have le : n ≤ n+2 := by omega
  have h : S.card = n := prefix_card le
  have j (i : Fin (n+2)) (hi : n ≤ i.val) : i ∉ S := by
    simp only [S,prefixSet,le,↓reduceDIte]
    intro a
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp a
    exact l.isLt.not_ge hi
  refine ⟨n+2,p,q,S,h,j p le_rfl,j q (Nat.le_succ _),?_,by rw [h]⟩
  intro e
  exact Nat.ne_of_lt (Nat.lt_succ_self n) (congrArg Fin.val e)

theorem PatchIdentity.weak_trace (split : PatchIdentity γ f a W k B)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (moment : HighMoment γ (f 0)) (z : 0 < T)
    (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W)
    (growth : StrictMono σ) (w : TestsLimit f T (physical k B W) σ v)
    (b : bounded f T v)
    (cap : ∀ m N, Cap (times T) volume (lift f (Compactness.scaled f (physical k B W) m N)) A)
    (hn : 0 < n) (g : Factors n) (m : ∀ i, Profile (g i).val)
    (dp : 0 < δ) (dt : δ < T) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    ∃ Z, PatchRate γ δ T f a g v Z ∧ WeakTrace δ T (productPair v g) Z := by
  obtain ⟨R,p,q,S,rfl,hp,hq,ne,eq⟩ := two_hidden n
  obtain ⟨Z,j,i,e⟩ := split.ramps h info moment z c bp bd dual growth w b cap hp hq ne eq
    hn g m dp dt lp lower
  obtain ⟨D,dom⟩ := patch_domination g m lp lower
  exact ⟨Z,j,dp,dt,i,patch_pair_integrable (h.reference moment).toRegular b ⟨dp,dt⟩
    (fun t ht => dom t (Ioc_subset_Icc_self ht)),e⟩

end KacLandau.Hierarchy.Bridge
end
