import KacLandau.HierarchyPatchBest
import KacLandau.BarrierSpatial

/-! # Spatial comparison for a compact expanding subsolution -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Expansion

theorem line {φ : Velocity → ℝ} (d : ContDiff ℝ 2 φ) (x u : Velocity) :
    Tendsto (fun j => centered (fun s : ℝ => φ (x + s • u)) (radius j)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x u u)) := by
  let p (s : ℝ) := fderiv ℝ φ (x + s • u) u
  let q (s : ℝ) := fderiv ℝ (fderiv ℝ φ) (x + s • u) u u
  have k (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • u) u s := by
    simpa using ((hasDerivAt_id' s).smul_const u).const_add x
  have f (s : ℝ) : HasDerivAt (fun t : ℝ => φ (x + t • u)) (p s) s :=
    (d.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)
  have h := d.fderiv_right (m := 1) (by norm_num)
  have g (s : ℝ) : HasDerivAt p (q s) s := by
    have z := ((h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)).clm_apply
      (hasDerivAt_const s u)
    simpa [p,q,Function.comp_def] using z
  have c : Continuous q := by
    have cm := h.continuous_fderiv (by decide)
    unfold q
    fun_prop
  simpa only [q,zero_smul,add_zero] using centered_lim f g c.continuousAt


def cap (R : ℝ) (z x : Velocity) := R - kinetic (x-z)

def curvature (q : ℝ) (u : Velocity) : Mat :=
  fun i j => 8 * (u i * u j) - if i = j then 4*q else 0

theorem evaluate (q : ℝ) (u v : Velocity) :
    form (curvature q u) v.ofLp v.ofLp = 8 * ⟪u,v⟫^2 - 4*q*kinetic v := by
  simp only [form,curvature,contract,outer,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq,mem_univ,ite_true,kinetic_vec,vecSq,PiLp.inner_apply,Real.inner_apply]
  rw [sq,sum_mul_sum,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

theorem compare {R c : ℝ} {z x : Velocity} {g : Velocity → ℝ}
    (d : ContDiff ℝ 2 g) (p : 0 ≤ c)
    (m : ∀ᶠ y in 𝓝 x, c * cap R z y ^ 2 - g y ≤ c * cap R z x ^ 2 - g x)
    (v : Velocity) :
    c * form (curvature (cap R z x) (x-z)) v.ofLp v.ofLp ≤
      form (hess g x) v.ofLp v.ofLp := by
  rw [evaluate,show form (hess g x) v.ofLp v.ofLp = fderiv ℝ (fderiv ℝ g) x v v from
    (expand_bilinear (ContinuousLinearMap.id ℝ Velocity) _ v v).symm]
  have e (s : ℝ) : cap R z (x + s • v) =
      cap R z x - 2*s*⟪x-z,v⟫ - s^2*kinetic v := by
    rw [cap,show x + s • v - z = x - z + s • v by abel,cap]
    simp only [kinetic,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  have h := (show Continuous (fun s : ℝ => x + s • v) by fun_prop).continuousAt (x := 0) |>.tendsto
  simp only [zero_smul,add_zero] at h
  have j := h.eventually m
  refine ge_of_tendsto (line d x v) ?_
  have l := radius_lim.neg
  rw [neg_zero] at l
  filter_upwards [radius_lim.eventually j,l.eventually j] with k a b
  simp only [e] at a b
  simp only [centered,zero_smul,add_zero]
  rw [le_div_iff₀ (pow_pos (radius_pos k) 2)]
  linarith only [a,b,mul_nonneg p (sq_nonneg (radius k^2 * kinetic v))]

theorem positive_pair {H : Mat} (p : ∀ v : Velocity, 0 ≤ form H v.ofLp v.ofLp)
    {γ : ℝ} {P : PDF Velocity} (h : Spatial γ P.val) (v : Velocity) :
    0 ≤ contract (aBar γ P.val v) H := by
  have a (i j : Axis) :
      Integrable (fun w => diffusion γ (v-w) i j * H i j) P.prob :=
    ((h.ma i j).inner_int h.rap v).mul_const _
  have b (i : Axis) : Integrable (fun w => ∑ j, diffusion γ (v-w) i j * H i j) P.prob :=
    integrable_finsetSum univ fun j _ => a i j
  have e : (∫ w, contract (diffusion γ (v-w)) H ∂P.prob) = contract (aBar γ P.val v) H := by
    unfold contract
    rw [integral_finsetSum _ fun i _ => b i]
    simp only [integral_finsetSum _ (fun j _ => a _ j),integral_mul_const,aBar,← Mild.inner]
  rw [← e]
  refine integral_nonneg fun w => ?_
  change (0:ℝ) ≤ contract (diffusion γ (v-w)) H
  have s := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => p (spin i j (v-w))
  rw [sum_spin_form] at s
  have k : 0 ≤ contract (transverse (v-w)) H := by linarith
  simpa only [contract,diffusion,mul_assoc,← mul_sum] using
    mul_nonneg (Real.rpow_nonneg (norm_nonneg (v-w)) γ) k

end KacLandau.Expansion
end
