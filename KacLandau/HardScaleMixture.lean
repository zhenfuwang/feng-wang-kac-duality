import KacLandau.HardScaleDensity
import KacLandau.JointFisherTensor
import KacLandau.Maxwell
import KacLandau.ClassicalFisher

/-!
# Positive tensor data with controlled joint information

A small mixture is taken in the one-particle law, before tensorization.
The Fisher bound uses convexity for one particle and additivity for the
mixture. Mixing the two joint laws would destroy independence.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology ContDiff ENNReal
namespace KacLandau.HardScale

open Appendix
variable {P Q : PDF Velocity} {δ ε M : ℝ} {n : ℕ}

def mix (d : δ ∈ Icc (0:ℝ) 1) (P Q : PDF Velocity) : PDF Velocity where
  val x := (1 - δ) * P x + δ * Q x
  meas := (measurable_const.mul P.meas).add (measurable_const.mul Q.meas)
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr d.2) (P.nonneg x))
    (mul_nonneg d.1 (Q.nonneg x))
  int := (P.int.const_mul _).add (Q.int.const_mul _)
  mass := by
    rw [integral_add (P.int.const_mul _) (Q.int.const_mul _), integral_const_mul,
      integral_const_mul, P.mass, Q.mass]
    ring

theorem mix_apply (d : δ ∈ Icc (0:ℝ) 1) (P Q : PDF Velocity) (x : Velocity) :
    mix d P Q x = (1 - δ) * P x + δ * Q x := rfl

theorem dilate_mix (p : 0 < ε) (d : δ ∈ Icc (0:ℝ) 1) (P Q : PDF Velocity) :
    dilate p (mix d P Q) = mix d (dilate p P) (dilate p Q) := by
  apply (PDF.mk.injEq ..).mpr
  funext x
  change dilate p (mix d P Q) x = mix d (dilate p P) (dilate p Q) x
  simp only [mix_apply, dilate_apply]
  ring

theorem mix_smooth (d : δ ∈ Icc (0:ℝ) 1) (a : ContDiff ℝ ∞ P.val)
    (b : ContDiff ℝ ∞ Q.val) : ContDiff ℝ ∞ (mix d P Q).val :=
  (contDiff_const.mul a).add (contDiff_const.mul b)

theorem tensor_smooth (h : ContDiff ℝ ∞ P.val) (n : ℕ) :
    ContDiff ℝ ∞ (P.tensor n).val := by
  change ContDiff ℝ ∞ (fun x : Config n => ∏ i, P (x i))
  exact contDiff_prod (f := fun i (x : Config n) => P (x i)) fun i _ =>
    h.comp (show ContDiff ℝ ∞ (fun x : Config n => x i) by fun_prop)

theorem mix_gaussian (d : δ ∈ Icc (0:ℝ) 1) (u : 0 < δ) (a : ContDiff ℝ ∞ P.val)
    (k : HasCompactSupport P.val) : GaussianBounds (mix d P Equilibrium.law) := by
  obtain ⟨C,c⟩ := core_le_gaussian k a.continuous
  refine ⟨δ,C+δ,u,fun x => ⟨le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr d.2) (P.nonneg _)),?_⟩⟩
  rw [mix_apply,add_mul]
  exact add_le_add ((mul_le_of_le_one_left (P.nonneg _) (sub_le_self _ d.1)).trans (c x)) le_rfl

/-- The positive mixture agrees with a multiple of the Maxwellian off a
compact set. Its logarithmic gradient therefore has all the required
weighted moments, even if the compact part vanishes at some points. -/
theorem mix_initial (d : δ ∈ Icc (0:ℝ) 1) (u : 0 < δ) (a : ContDiff ℝ ∞ P.val)
    (k : HasCompactSupport P.val) (γ : ℝ) : FiniteFisher γ (mix d P Equilibrium.law) := by
  let R := mix d P Equilibrium.law
  have r : ContDiff ℝ 1 R.val := (mix_smooth d a maxwell_smooth).of_le (by norm_cast)
  have pos : ∀ x, 0 < R x := (mix_gaussian d u a k).positive
  let s (v : Velocity) := grad (fun x => Real.log (R x)) v
  let q (v : Velocity) := br (fisherOrder γ) v * vecSq (fun i => -v i)
  have m : Growth q := (br_growth _).mul (growth_sum univ (h := fun i v => (-v i)^2)
      fun i _ => (axis_growth i).neg.pow 2)
  have i : Integrable (fun v => R v * q v) := by
    simp only [R,mix_apply,add_mul,mul_assoc]
    exact (((a.continuous.mul m.cont).integrable_of_hasCompactSupport
      k.mul_right).const_mul _).add
      ((Equilibrium.law.expect_int.mp (Equilibrium.moment q m)).const_mul _)
  have eq (v) (hv : v ∉ tsupport P.val) : s v = fun i => -v i := by
    have b : R.val =ᶠ[𝓝 v] fun x => δ * Equilibrium.law x := by
      filter_upwards [isClosed_tsupport P.val |>.isOpen_compl |>.mem_nhds hv] with x hx
      simp only [R,mix_apply,image_eq_zero_of_notMem_tsupport (show x ∉ tsupport P.val from hx),
        mul_zero,zero_add]
    funext j
    change fderiv ℝ (fun x => Real.log (R x)) v (basis j) = _
    rw [(((r.differentiable one_ne_zero v).hasFDerivAt.log (pos v).ne').fderiv),
      _root_.smul_apply,smul_eq_mul, b.fderiv_eq,
      fderiv_const_mul (maxwell_smooth.differentiable (by simp) v),
      _root_.smul_apply,smul_eq_mul]
    have e : fderiv ℝ Equilibrium.law.val v (basis j) = Equilibrium.law v * -v j :=
      Equilibrium.law_dx j v
    have t : R v = δ * Equilibrium.law v := b.self_of_nhds
    rw [e,← mul_assoc δ,← t,← mul_assoc,inv_mul_cancel₀ (pos v).ne',one_mul]
  apply FiniteFisher.of_log r
  rw [PDF.expect_int]
  let g (v : Velocity) := R v * (br (fisherOrder γ) v * vecSq (s v))
  have c : Continuous g := by
    have l := r.log (fun x => (pos x).ne')
    have f (j) : Continuous (fun v => s v j) :=
      (l.continuous_fderiv (by decide)).clm_apply continuous_const
    exact r.continuous.mul ((br_cont _).mul (continuous_finsetSum _ fun j _ => (f j).pow 2))
  have z : HasCompactSupport (fun v => g v - R v * q v) := by
    apply HasCompactSupport.intro k.isCompact
    intro v hv
    simp only [g,q,eq v hv,sub_self]
  have j : Integrable (fun v => g v - R v * q v) := (c.sub (r.continuous.mul m.cont)).integrable_of_hasCompactSupport z
  change Integrable g
  simpa only [sub_add_cancel] using j.fun_add i

theorem tensor_factor {γ : ℝ} (f : FiniteFisher γ P) (n : ℕ) :
    (P.tensor n).jointFisher = ENNReal.ofReal (n:ℝ) * (P.tensor 1).jointFisher := by
  obtain ⟨s,i⟩ := f
  rw [i.tensor_jointFisher n,i.tensor_jointFisher 1,Nat.cast_one,one_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg n)]

theorem dilated_factor {γ : ℝ} (f : FiniteFisher γ P) (p : 0 < ε) (n : ℕ) :
    ((dilate p P).tensor n).jointFisher =
      ENNReal.ofReal (n:ℝ) * ((dilate p P).tensor 1).jointFisher := by
  rw [← dilate_tensor,← dilate_tensor,dilate_fisher,dilate_fisher,tensor_factor f n,
    mul_left_comm]

open JointFisher

/-- Convexity, stated with a common upper bound for the two component laws. -/
theorem mix_one_le (d : δ ∈ Icc (0:ℝ) 1) (m : 0 ≤ M)
    (a : (P.tensor 1).jointFisher ≤ ENNReal.ofReal M)
    (b : (Q.tensor 1).jointFisher ≤ ENNReal.ofReal M) :
    ((mix d P Q).tensor 1).jointFisher ≤ ENNReal.ofReal M := by
  apply (JointFisher.le_iff m).mpr
  intro v
  have y := (JointFisher.le_iff m).mp a v
  have z := (JointFisher.le_iff m).mp b v
  obtain ⟨C,c⟩ := (integrand_support v).exists_bound_of_continuous (integrand_cont v)
  have j (R : PDF Velocity) : Integrable (fun x : Config 1 => R (x 0) * integrand v x) := by
    simpa only [PDF.tensor_apply, Fin.prod_univ_one] using (R.tensor 1).int.mul_bdd
      (integrand_cont v).aestronglyMeasurable (ae_of_all _ c)
  rw [PDF.expect] at y z ⊢
  simp only [PDF.tensor_apply,Fin.prod_univ_one,mix_apply,add_mul,mul_assoc] at y z ⊢
  rw [integral_add ((j P).const_mul _) ((j Q).const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr d.2))
    (mul_le_mul_of_nonneg_left z d.1)).trans ?_
  exact le_of_eq (by ring)

end KacLandau.HardScale
end
