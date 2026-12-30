import KacLandau.HierarchyIdentifyEquation

/-! # Approximation of second derivatives by compact product densities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense
open ContinuousLinearMap

def bump (m : ℕ) : ContDiffBump (0:Velocity) :=
  ⟨radius m / 2, radius m, half_pos (radius_pos _), half_lt_self (radius_pos _)⟩

def atom (m : ℕ) := (Trace.normalize (bump m)).choose

theorem atom_profile (m : ℕ) : Profile (atom m).val :=
  (Trace.normalize (bump m)).choose_spec.1

theorem atom_compact (m : ℕ) : HasCompactSupport (atom m).val :=
  (Trace.normalize (bump m)).choose_spec.2.1

def pdf (m : ℕ) (n : ℕ) := product (fun _ : Fin n => atom m)

abbrev K (m : ℕ) : Config n → ℝ := (pdf m n).val

theorem smooth (m : ℕ) : ContDiff ℝ 2 (K (n := n) m) :=
  product_smooth _ fun _ => atom_profile m

theorem supported (m : ℕ) {x : Config n} (p : K m x ≠ 0) : ‖x‖ ≤ radius m := by
  refine (pi_norm_le_iff_of_nonneg (radius_pos m).le).mpr fun i => ?_
  obtain ⟨R,h,y⟩ := (Trace.normalize (bump m)).choose_spec.2.2
  by_contra! l
  have d := (bump m).zero_of_le_dist (x := x i) (by rw [dist_zero_right]; exact l.le)
  rw [y] at d
  exact p (Finset.prod_eq_zero (Finset.mem_univ i) ((mul_eq_zero.mp d).resolve_left h.ne'))

theorem compact (m : ℕ) : HasCompactSupport (K (n := n) m) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (radius m))
    fun _ h => by_contra fun l => h (by rw [Metric.mem_closedBall,dist_zero_right]; exact supported m l)

def shift (y : Velocity) (m : ℕ) : PDF Velocity where
  val x := atom m (x-y)
  meas := (atom m).meas.comp (measurable_id.sub_const _)
  nonneg _ := PDF.nonneg _ _
  int := ((atom_profile m).smooth.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    ((atom_compact m).comp_homeomorph (Homeomorph.subRight y))
  mass := by rw [integral_sub_right_eq_self]; exact (atom m).mass

theorem shift_compact (y : Velocity) (m : ℕ) : HasCompactSupport (shift y m).val :=
  (atom_compact m).comp_homeomorph (Homeomorph.subRight y)

theorem shift_profile (y : Velocity) (m : ℕ) : Profile (shift y m).val :=
  Trace.profile_compact ((atom_profile m).smooth.comp (contDiff_id.sub contDiff_const))
    (shift_compact y m)

theorem dd_shift (m : ℕ) (y v w : Config n) :
    dd v w (fun x => K m (x-y)) = fun x => dd v w (K m) (x-y) := by
  funext x
  exact dd_comp v w x (ContinuousLinearMap.id ℝ _) (fun z => (hasFDerivAt_id z).sub_const y)
    (contDiff_id.sub contDiff_const) (smooth m)

theorem small : Tendsto (fun m => Function.support (K (n := n) m)) atTop (𝓝 0).smallSets := by
  rw [tendsto_smallSets_iff]
  intro s hs
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [radius_lim.eventually (gt_mem_nhds hr)] with j hj x hx
  exact e (by rw [Metric.mem_ball,dist_zero_right]; exact (supported j hx).trans_lt hj)

theorem pt {ψ : Config n → ℝ} (d : Continuous ψ) (x : Config n) :
    Tendsto (fun m => (K m ⋆[mul ℝ ℝ] ψ) x) atTop (𝓝 (ψ x)) :=
  convolution_tendsto_right (μ := volume) (k := fun _ => x) (g := fun _ => ψ)
    (Eventually.of_forall fun j => (pdf j n).nonneg)
    (Eventually.of_forall fun j => (pdf j n).mass)
    small (Eventually.of_forall (fun _ => d.aestronglyMeasurable))
    ((d.tendsto x).comp tendsto_snd) tendsto_const_nhds

theorem hessian (k ψ : Config n → ℝ) (i : Integrable k) (d : ContDiff ℝ 2 ψ)
    (p : HasCompactSupport ψ) (v w : Config n) :
    dd v w (k ⋆[mul ℝ ℝ] ψ) = k ⋆[mul ℝ ℝ] dd v w ψ := by
  have e := p.contDiff_convolution_right (mul ℝ ℝ) i.locallyIntegrable d
  rw [show dd v w (k ⋆[mul ℝ ℝ] ψ) = dir v (dir w (k ⋆[mul ℝ ℝ] ψ)) from
    funext fun _ => (dir_dir _ _ _ e).symm,
    conv_deriv w i (d.of_le (by decide)) p,conv_deriv v i (dir_d w d) (Moll.dir_compact w p)]
  exact congrArg (fun z => k ⋆[mul ℝ ℝ] z) (funext fun x => dir_dir _ _ x d)

end Dense

end KacLandau.Hierarchy.Exchange.Physical
end
