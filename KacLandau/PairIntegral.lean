import KacLandau.PairLog

/-! # Integrating the regular part of the pair estimate -/

noncomputable section
open MeasureTheory
namespace KacLandau

theorem prod_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ} {g : X → ℝ}
    (m : AEStronglyMeasurable f (μ.prod ν)) (n : ∀ z, 0 ≤ f z) (h : Integrable g μ)
    (b : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν ∧ (∫ y, f (x,y) ∂ν) ≤ g x) :
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ ∫ x, g x ∂μ := by
  have a : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
    h.mono_nonneg m.integral_prod_right' (ae_of_all _ fun _ => integral_nonneg fun _ => n _)
      (b.mono fun _ p => p.2)
  have i := (integrable_prod_iff m).mpr ⟨b.mono fun _ p => p.1,by
    simp only [Real.norm_of_nonneg (n _)]
    exact a⟩
  exact ⟨i,(integral_prod f i).le.trans (integral_mono_ae a h (b.mono fun _ p => p.2))⟩

def bulk (γ : ℝ) (P : PDF Velocity) (D : Velocity → ℝ) (z : Velocity × Velocity) :=
  D z.1 * (P z.2 * pairPower γ (z.1-z.2))

variable {γ M N : ℝ} {P : PDF Velocity} (s : Slice γ M N P)
  (b : Offset) (a : Profile P.val)
include s a

theorem Slice.bulk_int :
    Integrable (bulk γ P (b.diss P)) ∧
      (∫ z, bulk γ P (b.diss P) z) ≤ powerConst M N * b.amount γ P := by
  have l : -2 ≤ 2*γ+4 := by linarith [s.lo]
  have r : 2*γ+4 ≤ 6 := by linarith [s.hi]
  have q : 0 ≤ powerConst M N := zero_le_one.trans (powerConst_ge s.one s.large)
  have n (z) : 0 ≤ bulk γ P (b.diss P) z :=
    mul_nonneg (b.diss_nn _ _) (mul_nonneg (P.nonneg _) (pairPower_nn _ _))
  have m : Measurable (bulk γ P (b.diss P)) :=
    ((b.diss_rap a).cont.measurable.comp measurable_fst).mul
      ((P.meas.comp measurable_snd).mul ((pairPower_meas γ).comp (measurable_fst.sub measurable_snd)))
  rw [Offset.amount,← integral_const_mul]
  refine prod_bound (μ := volume) (ν := volume) m.aestronglyMeasurable n
    ((b.full_rap γ a).integrable.const_mul _) (ae_of_all _ fun x => ?_)
  obtain ⟨i,h⟩ := s.power l r x
  refine ⟨(P.expect_int.mp i).const_mul (b.diss P x),?_⟩
  rw [P.expect] at h
  simp only [bulk,pairPower,Offset.full]
  rw [integral_const_mul]
  have j := h.trans (mul_le_mul_of_nonneg_left
    (br_mono (show 2*γ+4 ≤ 2*driftOrder γ by linarith [driftOrder_ge γ]) x) q)
  exact (mul_le_mul_of_nonneg_left j (b.diss_nn P x)).trans_eq (by ring)

end KacLandau
end
