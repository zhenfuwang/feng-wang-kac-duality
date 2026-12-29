import KacLandau.EntropyRootMonotone

/-!
# Smooth initial laws at an arbitrary restart time

Restarting a particle system creates correlations. To handle the
resulting configuration density, regularize its product with the
energy weight by the isotropic approximate identity. Truncations give
a common cap and an integrable majorant for the weighted densities.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
namespace KacLandau.Appendix.Restart
open Barrier Barrier.Entropy

variable {n : ℕ} {M : ℝ} {P : PDF (Config n)}

theorem smooth_mollifier {f : Config n → ℝ} (i : Integrable f) (m : ℕ) :
    ContDiff ℝ ∞ (Root.mollify m f) := by
  have d : ContDiff ℝ ∞ (Root.raw m : Config n → ℝ) :=
    (Root.ballBump m).contDiff.comp energy_smooth
  exact (Root.kernel_compact m).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) i.locallyIntegrable (d.div_const _)

theorem trunc_limit {u : ℕ → ℝ} {x : ℝ} (a : x ∈ Icc 0 M) (e : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k => truncateValue M (shrink k) (u k)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ?_
    (g := fun k => |x - u k| + min x (shrink k))
  · rw [dist_comm,Real.dist_eq]
    exact truncate_error (shrink_pos k) a _
  simpa only [sub_self,abs_zero,min_eq_right a.1,add_zero] using
    (e.const_sub x).abs.add ((tendsto_const_nhds (x := x)).min shrink_lim)

theorem core (ip : Integrable energy P.prob) (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (u : ℕ → Config n → ℝ) (D : Config n → ℝ), Integrable D ∧
      (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) ∧ ∀ x, u k x ∈ Icc 0 (2*M+1)) ∧
      ∀ᵐ x, (∀ k, u k x * scale x ≤ D x) ∧ Tendsto (fun k => u k x) atTop (𝓝 (P x)) := by
  let f (x) := P x * scale x
  have i : Integrable f := P.expect_int.mp (show Integrable scale P.prob from
    (integrable_const _).add ip)
  obtain ⟨r,D,_,j,_,e,_⟩ := Root.common i i
  let g (k : ℕ) (x) := Root.mollify (r k) f x / scale x
  let u (k : ℕ) (x) := cutoff k x * truncateValue M (shrink k) (g k x)
  refine ⟨u,D,j,fun k => ⟨?_,(cutoff_compact k).mul_right,fun x => ?_⟩,?_⟩
  · have y : ContDiff ℝ ∞ (cutoff k : Config n → ℝ) :=
      ((shellBump 0).contDiff.comp energy_smooth).comp (by fun_prop)
    have d : ContDiff ℝ ∞ (g k) := (smooth_mollifier i _).div
      (contDiff_const.add energy_smooth) (fun x => (scale_pos x).ne')
    unfold u truncateValue
    fun_prop
  · have h := (truncate_bounds m (shrink_pos k) (g k x)).1
    exact ⟨mul_nonneg (shellCut_nn _ _) h.1,
      (mul_le_of_le_one_left h.1 (shellCut_le _ _)).trans h.2⟩
  filter_upwards [b,e] with x hx he
  refine ⟨fun k => ?_,?_⟩
  · have q : 0 ≤ g k x := div_nonneg (Root.nn _ (fun y =>
      mul_nonneg (P.nonneg y) (scale_pos y).le) _) (scale_pos x).le
    have h := truncate_bounds m (shrink_pos k) (g k x)
    have a : u k x ≤ g k x := (mul_le_of_le_one_left h.1.1
      (shellCut_le _ _)).trans (h.2.trans_eq (max_eq_left q))
    exact (mul_le_mul_of_nonneg_right a (scale_pos _).le).trans
      ((div_mul_cancel₀ _ (scale_pos x).ne').le.trans ((le_abs_self _).trans (he.1 k)))
  have y := he.2.div_const (scale x)
  rw [show f x / scale x = P x from mul_div_cancel_right₀ _ (scale_pos _).ne'] at y
  have a := trunc_limit (u := fun k => g k x) (M := M) ⟨P.nonneg x,hx⟩ y
  have d : Tendsto (fun k => cutoff k x) atTop (𝓝 1) := by simpa using cutoff_limit x 1
  simpa only [one_mul] using d.mul a

def gaussianLaw (n : ℕ) := Equilibrium.law.tensor n

theorem gauss_pos (x : Config n) : 0 < gaussianLaw n x :=
  by
    change 0 < ∏ i, Equilibrium.law (x i)
    exact Finset.prod_pos fun _ _ => maxwell_positive _

theorem gauss_smooth (n : ℕ) : ContDiff ℝ ∞ (gaussianLaw n).val :=
  by
    change ContDiff ℝ ∞ (fun x : Config n => ∏ i, Equilibrium.law (x i))
    exact contDiff_prod (f := fun i (x : Config n) => Equilibrium.law (x i)) fun i _ =>
      maxwell_smooth.comp (show ContDiff ℝ ∞ (fun x : Config n => x i) by fun_prop)

theorem gauss_cap (x : Config n) : gaussianLaw n x ≤ Equilibrium.cap^n := by
  simpa only [gaussianLaw,PDF.tensor_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (f := fun i => Equilibrium.law (x i))
      (g := fun _ => Equilibrium.cap) (fun _ _ => Equilibrium.law.nonneg _)
      (fun _ _ => Equilibrium.bounded _)

theorem gauss_scale (n : ℕ) : Integrable (fun x => gaussianLaw n x * scale x) := by
  have a : GaussianBounds Equilibrium.law := ⟨1,1,one_pos,fun _ => by simp⟩
  exact (gaussianLaw n).expect_int.mp (show Integrable scale (gaussianLaw n).prob from
    (integrable_const _).add (initial_energy a n))

end KacLandau.Appendix.Restart
end
