import KacLandau.JointFisherDissipation

/-! # Monotonicity on smooth positive master trajectories from the integrated first variation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Angular
open MaxwellMolecules Finset
variable {γ : ℝ} {f : Config n → ℝ}

def production (γ : ℝ) (F : ℝ → PDF (Config n)) (r : ℝ) :=
  variation (potential (F r).val) (landauMaster γ n (F r).val)

/-- Classical space and time regularity for the unregularized master equation.
The differential identities are only required at almost every configuration.
The conditions on the first variation and angular fluxes are absolute
integrability, with no sign assumed. -/
structure ClassicalMaster (γ T : ℝ) (F : ℝ → PDF (Config n)) : Prop where
  smooth : ∀ r ∈ Icc 0 T, ContDiff ℝ 3 (F r).val
  positive : ∀ r ∈ Icc 0 T, ∀ x, 0 < F r x
  finite : ∀ r ∈ Icc 0 T, Integrable (density (F r))
  time : ∀ᵐ x, ContinuousOn (fun r => F r x) (Icc 0 T) ∧
    (∀ i, ContinuousOn (fun r => derivative (F r) i x) (Icc 0 T)) ∧
    ∀ r ∈ Ioo 0 T,
      HasDerivAt (fun q => F q x) (landauMaster γ n (F r).val x) r ∧
      ∀ i, HasDerivAt (fun q => derivative (F q) i x)
        (dir (unit i) (landauMaster γ n (F r).val) x) r
  spaceTime : Integrable (Function.uncurry (production γ F)) ((volume.restrict (Ioc 0 T)).prod volume)
  fluxes : ∀ᵐ r ∂volume.restrict (Ioc 0 T), ∀ l, Integrable (tangent l (flux γ l (F r).val))

namespace ClassicalMaster
variable {s : ℝ} (a : ClassicalMaster γ T F)
include a

theorem spatial (ht : t ∈ Icc 0 T) :
    (F t).jointFisher = ENNReal.ofReal (∫ x, density (F t) x) := by
  rw [PDF.jointFisher_eq_lintegral ((a.smooth t ht).of_le (by decide)),
    ofReal_integral_eq_lintegral_ofReal (a.finite t ht) (ae_of_all _ (density_nn _))]

theorem change (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (e : s ≤ t) :
    (∫ x, density (F t) x) - (∫ x, density (F s) x) =
      ∫ r in Ioc s t, ∫ x, production γ F r x := by
  have b : Integrable (Function.uncurry (production γ F)) ((volume.restrict (Ioc s t)).prod volume) :=
    a.spaceTime.mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc hs.1 ht.2) le_rfl) le_rfl)
  rw [← integral_sub (a.finite t ht) (a.finite s hs),integral_integral_swap b]
  apply integral_congr_ae
  filter_upwards [b.prod_left_ae,a.time] with x i h
  have d : ContinuousOn (fun r => density (F r) x) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => ((h.2.1 j).pow 2).div h.1
      (fun y hy => (a.positive y hy x).ne')
  have v (r) (hr : r ∈ Ioo s t) : HasDerivAt (fun q => density (F q) x) (production γ F r x) r := by
    have y : r ∈ Ioo 0 T := Ioo_subset_Ioo hs.1 ht.2 hr
    have k := Ioo_subset_Icc_self y
    exact density_derivative (a.smooth r k) (a.positive r k) (h.2.2 r y).1 (h.2.2 r y).2
  have c := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le e
    (d.mono (Icc_subset_Icc hs.1 ht.2)) v ((intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr i)
  rw [intervalIntegral.integral_of_le e] at c
  exact c.symm

theorem antitone (lo : -2 ≤ γ) (hi : γ ≤ 2) :
    AntitoneOn (fun r => (F r).jointFisher) (Icc 0 T) := by
  intro s hs t ht e
  change (F t).jointFisher ≤ (F s).jointFisher
  rw [a.spatial ht,a.spatial hs]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_nonpos,a.change hs ht e]
  apply integral_nonpos_of_ae
  refine ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs.1 ht.2) le_rfl) ?_
  filter_upwards [a.spaceTime.prod_right_ae,a.fluxes,ae_restrict_mem measurableSet_Ioc]
    with r b u y
  have k : r ∈ Icc 0 T := ⟨y.1.le,y.2⟩
  exact derivative_nonpos lo hi (a.smooth r k) (a.positive r k) u b

end ClassicalMaster
end JointFisher.Angular

end KacLandau
end
