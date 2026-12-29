import KacLandau.Blend
import KacLandau.IntegratedSystem

/-!
# The C_b² test class used immediately before (1.4)

Uniqueness in this class suffices, even though the collision approximations
are first known to solve the equation only on compactly supported tests.
The argument uses a partition depending on total energy.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {n : ℕ} {P : PDF (Config n)} {F G : ℝ → PDF (Config n)} {γ T : ℝ}

/-- Weak formulation with all C_b² spatial tests. -/
structure CbWeak (γ T : ℝ) (P : PDF (Config n)) (F : ℝ → PDF (Config n)) : Prop where
  initial : (F 0).prob = P.prob
  bounded : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, F t x ≤ M
  equation : ∀ φ : Config n → ℝ, CbTwo φ →
    ContinuousOn (fun t => ∫ x, φ x ∂(F t).prob) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, Integrable (landauMaster γ n φ) (F t).prob ∧
      HasDerivAt (fun s => ∫ x, φ x ∂(F s).prob) (∫ x, landauMaster γ n φ x ∂(F t).prob) t

structure UniqueCb (γ T : ℝ) (P : PDF (Config n)) (F : ℝ → PDF (Config n)) : Prop
    extends CbWeak γ T P F where
  unique : ∀ G, CbWeak γ T P G → ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, G t x = F t x

theorem CbWeak.compact (h : CbWeak γ T P F) (p : 0 < T) :
    BoundedWeak (landauMaster γ n) T P F := by
  obtain ⟨M,k⟩ := h.bounded
  exact ⟨h.initial,⟨_,cap_of_weak_cont p k (fun φ d c =>
    (h.equation _ (cb_of_compact (d.of_le (by norm_cast)) c)).1)⟩,
    fun _ d c => h.equation _ (cb_of_compact d c)⟩

theorem CbWeak.blend (h : CbWeak γ T P F) (a : -3 ≤ γ) (b : γ ≤ 1) (p : 0 < T)
    (g : BoundedWeak (landauMaster γ n) T P G) (k : ℕ) :
    CbWeak γ T P (fun t => blend k (F t) (G t)) := by
  have f := h.compact p
  have e := fun t (ht : t ∈ Icc 0 T) => BoundedWeak.same a b p f g k ht
  obtain ⟨A,r⟩ := f.bounded
  obtain ⟨B,s⟩ := g.bounded
  refine ⟨((e 0 (left_mem_Icc.mpr p.le)).initial (g.initial.trans f.initial.symm)).trans f.initial,
    ⟨A+B,?_⟩,fun φ d => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (e _ ht).cap (r t ht) (s t ht)
  let ψ := shellCut k * φ
  have l : ContDiff ℝ 2 ψ := (shellCut_smooth k).mul d.smooth
  have c : HasCompactSupport ψ := (shellCut_support k).mul_right
  have u := cb_of_compact l c
  have q (t) (ht : t ∈ Icc 0 T) :=
    ((e t ht).expect (d.integrable _) (u.integrable _) (u.integrable _)).2
  obtain ⟨x,y⟩ := h.equation _ d
  obtain ⟨x₁,y₁⟩ := f.equation _ l c
  obtain ⟨x₂,y₂⟩ := g.equation _ l c
  refine ⟨((x.add x₂).sub x₁).congr (fun _ ht => q _ ht),fun t ht => ?_⟩
  have eq : landauMaster γ n ψ = shellCut k * landauMaster γ n φ := shellCut_mul γ k d.smooth
  have j := (e t (Ioo_subset_Icc_self ht)).expect (y t ht).1 (eq ▸ (y₁ t ht).1)
    (eq ▸ (y₂ t ht).1)
  refine ⟨j.1,?_⟩
  have z := ((y t ht).2.add (y₂ t ht).2).sub (y₁ t ht).2
  rw [eq] at z
  refine (z.congr_deriv j.2.symm).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
  exact q v hv

theorem UniqueCb.compact (h : UniqueCb γ T P F) (a : -3 ≤ γ) (b : γ ≤ 1) (p : 0 < T) :
    UniqueWeak (landauMaster γ n) T P F := by
  have f := h.toCbWeak.compact p
  refine ⟨f,fun G g t ht => prob_eq_of_blends (fun k => BoundedWeak.same a b p f g k ht)
    (fun k => ?_)⟩
  have w := h.blend a b p g k
  have j := fun (H : ℝ → PDF (Config n)) => (integrated_iff (P := P) (F := H) p
    (fun φ d c => (master_consistent a b n φ d c).int')).mpr
  exact (j _ (w.compact p)).eq (j _ f) p (h.unique _ w) ht

def CbFamily (γ T : ℝ) (P : PDF Velocity) (H : Ensemble) :=
  ∀ n : ℕ, 0 < n → UniqueCb γ T (P.tensor n) (H n)

theorem CbFamily.master {R : PDF Velocity} {H : Ensemble} (h : CbFamily γ T R H)
    (a : -3 ≤ γ) (b : γ ≤ 1) (p : 0 < T) : MasterFamily γ T R H :=
  fun n hn => (h n hn).compact a b p

end KacLandau
end
