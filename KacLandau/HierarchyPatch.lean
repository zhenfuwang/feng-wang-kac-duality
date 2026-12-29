import KacLandau.HierarchyPatchJets
import KacLandau.HierarchyPatchJoint
import KacLandau.HierarchyPatchIdentity

/-! # Smooth adjoint tests on a final cylinder

The tensor of the retained labels is bounded below wherever the
product test is nonzero. Freeze time at the two ends of the cylinder
to obtain a globally bounded test with two bounded spatial derivatives.
Only the retained coordinates enter this test.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Bridge
open Rows
variable {f : Curve} {a : ScalarField} {n R : ℕ} {δ T L : ℝ}

theorem prefix_product_jet (g : Factors n) (m : ∀ i, Profile (g i).val)
    (le : n ≤ R) :
    ∃ A, 0 ≤ A ∧ ∀ x : Config R,
      JetBound (fun y => product g (y ∘ Fin.castLE le)) x A := by
  choose C _ b using fun i => (m i).jetBound 0
  simp only [pow_zero,div_one] at b
  let A := ∏ i, 4 * C i
  have u (x : Config R) : JetBound (fun y => product g (y ∘ Fin.castLE le)) x A :=
    JetBound.prod (f := fun i (y : Config R) => g i (y (Fin.castLE le i))) (W := C)
      Finset.univ fun i => JetBound.proj (Fin.castLE le i) (b i _)
  exact ⟨A,(u 0).nn,u⟩

theorem prefix_tensor_jet (h : Regular f a) (d : 0 < δ) (T : ℝ) (le : n ≤ R) :
    ∃ B, ∀ t ∈ Icc δ T, ∀ x : Config R,
      JetBound (fun y => (f t).tensor n (y ∘ Fin.castLE le)) x B := by
  obtain ⟨C,cp,c⟩ := h.rap.bound 0 δ d T
  obtain ⟨D,dp,r⟩ := h.rap₁.bound 0 δ d T
  obtain ⟨H,hp,u⟩ := h.rap₂.bound 0 δ d T
  simp only [pow_zero,div_one] at c r u
  let B := C+D+H
  have v (t) (ht : t ∈ Icc δ T) (x) : JetBound (f t).val x B :=
    JetBound.of_norm (h.profile (d.trans_le ht.1)).smooth
      ((c _ ht x).trans (by unfold B; linarith))
      ((r _ ht x).trans (by unfold B; linarith))
      ((u _ ht x).trans (by unfold B; linarith))
  refine ⟨∏ _ : Fin n, 4 * B,fun t ht x => ?_⟩
  exact JetBound.prod (f := fun i (y : Config R) => f t (y (Fin.castLE le i))) (W := fun _ => B)
    Finset.univ fun i => JetBound.proj (Fin.castLE le i) (v t ht _)

theorem patch_domination (g : Factors n) (m : ∀ i, Profile (g i).val)
    (lp : 0 < L) (lower : ∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    ∃ M : ℝ, ∀ t ∈ Icc δ T, ∀ x, product g x ≤ M * (f t).tensor n x := by
  obtain ⟨A,ap,j⟩ := prefix_product_jet g m le_rfl
  refine ⟨A/L,fun t ht x => ?_⟩
  by_cases e : product g x = 0
  · rw [e]
    exact mul_nonneg (div_nonneg ap lp.le) (((f t).tensor n).nonneg _)
  have v : |product g x| ≤ A := (j x).val
  exact ((le_abs_self _).trans v).trans
    ((div_mul_cancel₀ A lp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (lower t ht x e) (div_nonneg ap lp.le)))

theorem patch_factor (g : Factors n) (P Q : PDF Velocity) (le : n ≤ R)
    (x : Config R) (c : ℝ) (y : c * Q.tensor n (x ∘ Fin.castLE le) =
      product g (x ∘ Fin.castLE le)) :
    c * Q.tensor R x = product (mix (extend g P R) (prefixSet n R) Q) x := by
  let S := prefixSet n R
  let G := mix (extend g P R) S Q
  have r : (∏ i ∈ S, Q (x i)) = Q.tensor n (x ∘ Fin.castLE le) := by
    rw [show S = Finset.univ.image (Fin.castLE le) by simp [S,prefixSet,le],
      Finset.prod_image (Fin.castLE_injective le).injOn]
    rfl
  have j : (∏ i ∈ S, G i (x i)) = product g (x ∘ Fin.castLE le) := by
    rw [show S = Finset.univ.image (Fin.castLE le) by simp [S,prefixSet,le],
      Finset.prod_image (Fin.castLE_injective le).injOn]
    change _ = ∏ i, g i (x (Fin.castLE le i))
    refine Finset.prod_congr rfl fun i hi => ?_
    have q : Fin.castLE le i ∈ S := by
      simp only [S,prefixSet,le,↓reduceDIte]
      exact Finset.mem_image_of_mem _ hi
    simp [G,mix,q,extend]
  have k : (∏ i ∈ Sᶜ, G i (x i)) = ∏ i ∈ Sᶜ, Q (x i) :=
    Finset.prod_congr rfl fun i hi => by simp [G,mix,Finset.mem_compl.mp hi]
  change c * (∏ i, Q (x i)) = ∏ i, G i (x i)
  rw [← Finset.prod_mul_prod_compl S (fun i => Q (x i)),
    ← Finset.prod_mul_prod_compl S (fun i => G i (x i)),r,j,k,← mul_assoc,y]

theorem patch (h : Regular f a) (g : Factors n) (m : ∀ i, Profile (g i).val)
    (d : 0 < δ) (dt : δ < T) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ T, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x)
    (le : n ≤ R) :
    ∃ U : ℝ → Config R → ℝ, SmoothTest U ∧
      (∀ t (x y : Config R), x ∘ Fin.castLE le = y ∘ Fin.castLE le → U t x = U t y) ∧
      ∀ t ∈ Icc δ T, ∀ (P : PDF Velocity) x,
        U t x * (f t).tensor R x = product (mix (extend g P R) (prefixSet n R) (f t)) x := by
  let τ (t : ℝ) := min T (max δ t)
  have mem (t) : τ t ∈ Icc δ T := ⟨le_min dt.le (le_max_left _ _),min_le_left _ _⟩
  let V (x : Config R) := x ∘ Fin.castLE le
  let P (x : Config R) := product g (V x)
  let D (t) (x : Config R) := (f (τ t)).tensor n (V x)
  let U (t) := P / D t
  obtain ⟨A,_,p⟩ := prefix_product_jet g m le
  obtain ⟨B,b⟩ := prefix_tensor_jet h d T le
  have j (t x) : JetBound (U t) x (quotientBound A B L) :=
    quotient_jet (p x) (b _ (mem t) x) lp (fun y => lower _ (mem t) (V y))
  have mv : Measurable V := Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE le i)
  have md : Joint D := by
    apply joint_of_cont
    · intro t _ x
      have c : Continuous τ := continuous_const.min (continuous_const.max continuous_id)
      have k : ContinuousAt (fun s => (τ s,V x)) t :=
        (c.prodMk continuous_const).continuousAt
      exact (Trace.tensor_joint h (d.trans_le (mem t).1) (V x)).tendsto.comp k.tendsto
    intro t _
    exact ((f (τ t)).tensor n).meas.comp mv
  have mu : Joint U := (((product g).meas.comp mv).comp measurable_snd).div md
  refine ⟨U,smoothTest_of_jet mu (fun t _ => j t),?_,?_⟩
  · intro t x y e
    simp only [U,P,D,V,Pi.div_apply,e]
  intro t ht Q x
  refine patch_factor g Q _ le x _ ?_
  have e : τ t = t := (congrArg (min T) (max_eq_right ht.1)).trans (min_eq_right ht.2)
  have w := quotient_mul (P := P) (D := D t) lp (fun y => lower _ (mem t) (V y)) x
  change U t x * (f (τ t)).tensor n (V x) = P x at w
  rw [e] at w
  exact w

end KacLandau.Hierarchy.Bridge
end
