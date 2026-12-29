import KacLandau.HierarchySliceLift

/-! # Representatives determined by all the finite spatial slices -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

variable {U : ℕ → ℝ × Config n → ℝ} {Z F : ℝ × Config n → ℝ}

structure SlicesAt (f : Curve) (T : ℝ) (v : Levels) (Φ : Family)
    (σ : ℕ → ℕ) (B : ℝ) (F : ℝ × Config n → ℝ) : Prop where
  ae : ∀ᵐ t ∂times T, (fun x => F (t,x)) =ᵐ[volume] spatialLift f v n t
  meas : ∀ t ∈ Ioc 0 T, Measurable (fun x => F (t,x))
  bound : ∀ t ∈ Ioc 0 T, MemLp (fun x => F (t,x)) 2 ∧ (∫ x, F (t,x)^2) ≤ B^2
  support : ∀ t ∈ Ioc 0 T, ∀ᵐ x, (f t).tensor n x = 0 → F (t,x) = 0
  limit : ∀ t ∈ Ioc 0 T, WeakAt (sequenceAt f Φ σ n t) (fun x => F (t,x))

theorem Interior.slices (e : Interior γ T f a v Φ σ n)
    (h : Regular f a) (d : TestsLimit f T Φ σ v)
    (cap : ∀ N, Cap (times T) volume (lift f (Compactness.scaled f Φ n N)) B)
    (vc : Cap (times T) volume (lift f (v n)) B)
    (b : ∀ t j, MemLp (sequenceAt f Φ σ n t j) 2 ∧
      (∫ x, sequenceAt f Φ σ n t j x ^ 2) ≤ B^2) :
    ∃ F : ℝ × Config n → ℝ, SlicesAt f T v Φ σ B F := by
  classical
  choose Y m i r z y using fun t : Ioc 0 T => e.at_time h t.property (b t)
  let F (p : ℝ × Config n) := if ht : p.1 ∈ Ioc 0 T then Y ⟨p.1,ht⟩ p.2 else 0
  have eq (t) (ht : t ∈ Ioc 0 T) : (fun x => F (t,x)) = Y ⟨t,ht⟩ := by
    funext x
    simp only [F,ht,↓reduceDIte]
  have it : ∀ᵐ t ∂times T, t ∈ Ioc 0 T := by
    rw [times,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have u (t) (ht : t ∈ Ioc 0 T) : MemLp (fun x => F (t,x)) 2 ∧
      (∫ x, F (t,x)^2) ≤ B^2 := by
    simp only [F,ht,↓reduceDIte]
    exact ⟨i ⟨t,ht⟩,r ⟨t,ht⟩⟩
  have l (t) (ht : t ∈ Ioc 0 T) : WeakAt (sequenceAt f Φ σ n t) (fun x => F (t,x)) :=
    (eq t ht).symm ▸ y ⟨t,ht⟩
  refine ⟨F,spatial_identification (F := F) (fun j => cap (σ j)) vc (lifted_tests h d n)
    (it.mono fun t ht => (u _ ht).1) (it.mono fun t ht => l t ht),
    fun t ht => (eq t ht).symm ▸ m ⟨t,ht⟩,u,?_,l⟩
  intro t ht
  simp only [F,ht,↓reduceDIte]
  exact z ⟨t,ht⟩

theorem SlicesAt.products (b : SlicesAt f T v Φ σ B F) (e : Interior γ T f a v Φ σ n)
    (g : Factors n) (m : ∀ i, Profile (g i).val)
    (dp : 0 < δ) (dt : δ < τ) (le : τ ≤ T) (lp : 0 < L)
    (lower : ∀ t ∈ Icc δ τ, ∀ x, product g x ≠ 0 → L ≤ (f t).tensor n x) :
    ∃ Y Z, PatchRate γ δ τ f a g v Z ∧
      Y =ᵐ[volume.restrict (Icc δ τ)] Trace.productPair v g ∧
      AbsolutelyContinuousOnInterval Y δ τ ∧
      (∀ᵐ t ∂volume.restrict (Icc δ τ), HasDerivAt Y (Z t) t) ∧
      ∀ t ∈ Ioc δ τ, (∫ x, F (t,x) * rootTest f g t x) = Y t := by
  obtain ⟨Y,Z,a',ae,ac,d,l⟩ := e g m dp dt le lp lower
  obtain ⟨_,dom⟩ := patch_domination g m lp lower
  refine ⟨Y,Z,a',ae.symm,ac,d,fun t ht => ?_⟩
  have s := Ioc_subset_Icc_self ht
  exact tendsto_nhds_unique
    (b.limit t ⟨dp.trans ht.1,ht.2.trans le⟩ _ (rootTest_l2 (dom t s)))
    ((l t ht).congr fun j => sampled_as_root g j (fun x hx => lp.trans_le (lower t s x hx)))


end KacLandau.Hierarchy.Bridge
end
