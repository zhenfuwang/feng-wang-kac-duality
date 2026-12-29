import KacLandau.SquareDistance

/-! # An upper bound on the growth rate of the squared L² distance -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

def distanceRate (γ M N : ℝ) := (54 * budget M N ^ 2 * M) / coercivity γ M

theorem distanceRate_nn {γ M N : ℝ} (h : 1 ≤ M) : 0 ≤ distanceRate γ M N :=
  div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans h)) (coercivity_pos _ h).le

variable {P Q : PDF Velocity} {p : Velocity → Vec} {γ M N : ℝ}

theorem Spatial.flux_ibp (d : Spatial γ P.val) :
    NullIntegral (fun v => P v * landau γ P.val v +
      ∑ i, dx i P.val v * flux γ P.val v i) := by
  have k := short_ibp (F := fun i v => flux γ P.val v i)
    d.flux_short d.diff d.rap.growth (fun i => (d.rap_dx i).growth)
  convert k using 1
  funext v
  simp only [landau,divergence,mul_comm (P.val v),add_comm,mul_comm (dx _ P.val v)]

theorem distance_flux (d : Spatial γ P.val) (u : InitialScore γ Q p)
    {a : Velocity → ℝ} (j : Rapid a) (h : ∀ v, a v = landau γ P.val v) :
    (∫ v, (P v - Q v) * a v) =
      ∫ v, -dot (residual P Q p v) (flux γ P.val v) := by
  have b := d.flux_ibp.sub (u.ibp (F := fun i v => flux γ P.val v i) d.flux_short)
  have c : (fun v => -dot (residual P Q p v) (flux γ P.val v)) =
      fun v => (P v - Q v) * a v -
        ((P v * landau γ P.val v + ∑ i, dx i P.val v * flux γ P.val v i) -
          (Q v * divergence (fun i v => flux γ P.val v i) v +
            ∑ i, Q v * p v i * flux γ P.val v i)) := by
    funext v
    simp only [dot,residual,h,sub_mul,sum_sub_distrib,landau,divergence]
    ring
  rw [c,integral_sub (j.right_int (P.int.sub' Q.int)) b.int,b.zero,sub_zero]

theorem Slice.distance_le (s : Slice γ M N P) (d : Profile P.val) (e : NormalEnergy P)
    (u : InitialScore γ Q p) (m : ∀ᵐ v, Q v ≤ M)
    {a : Velocity → ℝ} (j : Rapid a) (h : ∀ v, a v = landau γ P.val v) :
    (∫ v, (P v - Q v) * a v) ≤ distanceRate γ M N * (information γ Q p + N) := by
  rw [distance_flux (show Spatial γ P.val from ⟨d,s.lo,s.hi⟩) u j h]
  have k : Integrable (momentDensity γ P) := P.expect_int.mp s.int
  have g (i) : Integrable (fun v => residual P Q p v i * flux γ P.val v i) :=
    (Spatial.flux_rapid (show Spatial γ P.val from ⟨d,s.lo,s.hi⟩) i).right_int
      ((d.rap_dx i).integrable.sub' (u.int_partial i))
  have r : Integrable (fun v => -dot (residual P Q p v) (flux γ P.val v)) :=
    (integrable_finsetSum univ (fun i _ => g i)).neg
  refine (integral_mono_ae r ((u.int.fun_add k).const_mul (distanceRate γ M N)) ?_).trans ?_
  · filter_upwards [s.cap,m] with v hv hq
    exact s.flux_le d p v e hv hq
  rw [integral_const_mul,integral_add u.int k]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (distanceRate_nn s.one)
  simpa only [P.expect,momentDensity] using s.bound

end KacLandau
end
