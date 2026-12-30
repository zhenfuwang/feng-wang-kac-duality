import KacLandau.HierarchyChargeClip
import KacLandau.EntropyBalanceLimit

/-! # Taking the local tests to the energy test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

theorem test_lp {g : Config n → ℝ} (P : PDF Velocity) (i : MemLp g 2 (law n P.prob))
    (k : ℕ) : MemLp (test k g) 2 (law n P.prob) ∧
    normSq P.prob (test k g) ≤ normSq P.prob g := by
  have d := i.mono ((cutoff_smooth k).continuous.aestronglyMeasurable.mul
    ((continuous_iff_continuousAt.mpr fun x => (slope_diff k x).continuousAt).comp_aestronglyMeasurable
      i.aestronglyMeasurable)) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs,test,Pi.mul_apply] using clip_le k g x)
  exact ⟨d,integral_mono d.integrable_sq i.integrable_sq (fun x => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_le k g x) 2)⟩

def mass (k : ℕ) (P : PDF Velocity) (g : Config n → ℝ) :=
  ∫ x, cutoff k x * energy k (g x) ∂law n P.prob

theorem mass_limit {g : Config n → ℝ} (P : PDF Velocity) (i : MemLp g 2 (law n P.prob)) :
    Tendsto (fun k => 2 * mass k P g) atTop (𝓝 (normSq P.prob g)) := by
  simp only [mass,← integral_const_mul,normSq]
  refine tendsto_integral_of_dominated_convergence (fun x => g x ^ 2)
    (fun k => ?_) i.integrable_sq (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact ((cutoff_smooth k).continuous.aestronglyMeasurable.mul
      ((continuous_iff_continuousAt.mpr fun x => (energy_diff k x).continuousAt).comp_aestronglyMeasurable
        i.aestronglyMeasurable)).const_mul _
  · have a := energy_nn k (g x)
    have b : 0 ≤ cutoff k x := shellCut_nn _ _
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (cutoff k x * energy k (g x)))]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left a (shellCut_le _ _)) zero_le_two).trans ?_
    rw [energy,← mul_div_assoc,div_le_iff₀ (by linarith [den_ge k (g x)] : 0 < 1 + den k (g x))]
    nlinarith [mul_le_mul_of_nonneg_left (den_ge k (g x)) (sq_nonneg (g x))]
  · have d : Tendsto (fun k => den k (g x)) atTop (𝓝 1) := by
      simpa only [den,zero_mul,add_zero,Real.sqrt_one] using
        ((radius_lim.mul_const (g x ^ 2)).const_add 1).sqrt
    have e := (tendsto_const_nhds (x := g x ^ 2)).div (d.const_add 1) (by norm_num)
    have c : Tendsto (fun k => cutoff k x) atTop (𝓝 1) := by
      simpa only [mul_one] using Barrier.Entropy.cutoff_limit x 1
    convert (c.mul e).const_mul 2 using 1 <;> try rfl
    congr 1
    ring

end KacLandau.Hierarchy.Exchange
end
