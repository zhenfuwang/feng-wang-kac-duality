import KacLandau.IntegratedWeak
import KacLandau.Reduction

/-! # Uniqueness as a space-time statement and the master equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace KacLandau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  {L : Generator X} {P : PDF X} {F G : ℝ → PDF X} {γ T : ℝ}

/-- Uniqueness is only required up to null sets in time and space. -/
structure UniqueIntegrated (L : Generator X) (T : ℝ) (P : PDF X) (F : ℝ → PDF X)
    : Prop extends IntegratedWeak L T P F where
  unique : ∀ G, IntegratedWeak L T P G →
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, G t x = F t x

variable [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]

theorem IntegratedWeak.eq (a : IntegratedWeak L T P F) (b : IntegratedWeak L T P G)
    (p : 0 < T) (e : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x, F t x = G t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (F t).prob = (G t).prob := by
  obtain ⟨M,m,h⟩ := a.cap p
  obtain ⟨N,n,k⟩ := b.cap p
  let g := (F t).val - (G t).val
  have i : Integrable g := (F t).int.sub (G t).int
  have u := weak_pairing (fun _ d c => a.cont d c) m h i
  have v := weak_pairing (fun _ d c => b.cont d c) n k i
  have w : (fun s => ∫ x, g x ∂(F s).prob) =ᵐ[volume.restrict (Icc 0 T)]
      fun s => ∫ x, g x ∂(G s).prob := by
    filter_upwards [e] with s hs
    rw [PDF.expect,PDF.expect]
    exact integral_congr_ae (hs.mono fun _ hx => congrArg (· * _) hx)
  have y := Measure.eqOn_of_ae_eq w u v (by rw [interior_Icc,closure_Ioo p.ne]) ht
  obtain ⟨f₁⟩ := Scheme.Start.exists_of_cap (P := F t) m (h t ht)
  obtain ⟨f₂⟩ := Scheme.Start.exists_of_cap (P := G t) n (k t ht)
  have j := ((F t).expect_int.mp (f₁.expect_int i)).sub' ((G t).expect_int.mp (f₂.expect_int i))
  dsimp only at y
  rw [PDF.expect,PDF.expect,← sub_eq_zero,
    ← integral_sub ((F t).expect_int.mp (f₁.expect_int i))
      ((G t).expect_int.mp (f₂.expect_int i))] at y
  have z := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => by
    rw [← sub_mul]; exact mul_self_nonneg (g x)) j).mp y
  apply withDensity_congr_ae
  filter_upwards [z] with x hx
  rw [← sub_mul] at hx
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp (mul_self_eq_zero.mp hx))

theorem unique_integrated_iff (p : 0 < T) (l : ∀ φ : X → ℝ, ContDiff ℝ 2 φ →
    HasCompactSupport φ → Integrable (L φ)) :
    UniqueIntegrated L T P F ↔ UniqueWeak L T P F := by
  constructor
  · intro h
    refine ⟨(integrated_iff p l).mp h.toIntegratedWeak,fun G b t ht => ?_⟩
    have a := (integrated_iff p l).mpr b
    exact a.eq h.toIntegratedWeak p (h.unique G a) ht
  intro h
  refine ⟨(integrated_iff p l).mpr h.toBoundedWeak,fun G b => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact PDF.same (h.unique G ((integrated_iff p l).mp b) t ht)

/-- Integral version of the particle systems, for N ≥ 1. -/
def IntegratedFamily (γ T : ℝ) (P : PDF Velocity) (F : Ensemble) :=
  ∀ n : ℕ, 0 < n → UniqueIntegrated (landauMaster γ n) T (P.tensor n) (F n)

theorem integrated_family_iff {Q : PDF Velocity} {H : Ensemble}
    (a : -3 ≤ γ) (b : γ ≤ 1) (p : 0 < T) :
    IntegratedFamily γ T Q H ↔ MasterFamily γ T Q H := by
  unfold IntegratedFamily MasterFamily
  exact forall_congr' fun n => forall_congr' fun _ => unique_integrated_iff p
    (fun φ d c => (master_consistent a b n φ d c).int')

end KacLandau
end
