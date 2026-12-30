import KacLandau.HierarchyDirectBlock

/-! # Identification of the energy term on each time slice -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

variable (c : Cylinder γ T f a v n k s B) (h : SmoothSolution γ M f a)
  (mom : HighMoment γ (f 0)) (hs : 0 < s) (sb : s < B) (bt : B ≤ T)


theorem heat_eq (t : ℝ) (ht : t ∈ Ioc 0 T)
    (d : ∀ i, MemLp (fun x => E i (t,x)) 2 volume) :
    let p := c.patch h mom hs sb bt
    heatSlice p E t = ramp s B t * thermal γ (f t) k (p.U t) (fun i x => E i (t,x)) := by
  let p := c.patch h mom hs sb bt
  have m : Measurable (p.U t) := p.eqn.field.joint.comp measurable_prodMk_left
  have r (i) := (sector_eq ((h.reference mom).spatial ht.1) k m d i).1
  change heatSlice p E t = ramp s B t * thermal γ (f t) k (p.U t) (fun i x => E i (t,x))
  rw [thermal,← integral_finsetSum _ (fun i _ => r i),← PDF.prob_tensor,PDF.expect,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ramp s B t * cutoff k x * (f t).tensor (n+1) x * curve k (p.U t x) *
      Moll.diffusionForm c.H E (t,x) = _
  rcases lt_or_ge s t with l|l
  · by_cases y : cutoff k x = 0
    · simp [sector,y]
    rw [split_form c (show t ∈ Ioc s T from ⟨l,ht.2⟩) x y]
    simp only [sector,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  have u : ramp s B t = 0 := by
    rw [ramp,max_eq_left (sub_nonpos.mpr l),min_eq_right (sub_nonneg.mpr sb.le)]
  simp only [u,zero_mul]

theorem test_eq (t : ℝ) (e : c.U t =ᵐ[volume] v (n+1) t) :
    test k ((c.patch h mom hs sb bt).U t) =ᵐ[law (n+1) (f t).prob] test k (v (n+1) t) := by
  rw [← PDF.prob_tensor]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [e] with x hx
  change cutoff k x * slope k (hood (n+1) k x * c.U t x) = _
  by_cases y : cutoff k x = 0
  · simp [test,y]
  have z := (Cylinder.hood_one (show x ∈ tsupport (cutoff k) from subset_tsupport _ y)).eq_of_nhds
  rw [z,one_mul,hx]
  rfl

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
