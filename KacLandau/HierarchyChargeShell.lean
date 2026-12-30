import KacLandau.HierarchyChargeTruncate
import KacLandau.HierarchyChargeTail
import KacLandau.HierarchyMollTruncation

/-! # Uniform cutoff bounds, including the two derivatives on the spatial cutoff -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}

def truncation (k : ℕ) : Moll.Truncation where
  val := energy k
  first := slope k
  second := curve k
  zero := by simp [energy]
  d := energy_diff k
  dd := slope_diff k
  cont := continuous_const.div ((continuous_iff_continuousAt.mpr fun x =>
    (den_diff k x).continuousAt).pow 3) fun x =>
      pow_ne_zero _ (zero_lt_one.trans_le (den_ge k x)).ne'
  bound := by
    refine ⟨1 / √(radius k),fun x => ?_⟩
    have p := radius_pos k
    have d := zero_lt_one.trans_le (den_ge k x)
    rw [Real.norm_eq_abs,slope,abs_div,abs_of_pos d,
      div_le_div_iff₀ d (by positivity),one_mul,← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  bound₂ := by
    refine ⟨1,fun x => ?_⟩
    have d := den_ge k x
    have a := one_le_pow₀ d (n := 3)
    rw [Real.norm_eq_abs,curve,abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one a

theorem rescaled (e d : Config n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, |dir e (cutoff k) x| ≤ radius k * C ∧
      |dd e d (cutoff k) x| ≤ radius k * C := by
  have s : ContDiff ℝ 2 (shellCut 0 : Config n → ℝ) := shellCut_smooth _
  have a : HasCompactSupport (shellCut 0 : Config n → ℝ) := shellCut_support _
  have b : HasCompactSupport (dir e (shellCut 0)) :=
    (a.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A e) (by simp)
  have c : HasCompactSupport (dd e d (shellCut 0)) :=
    ((a.fderiv ℝ).fderiv ℝ).comp_left
      (g := fun A : Config n →L[ℝ] Config n →L[ℝ] ℝ => A e d) (by simp)
  have j := (s.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  obtain ⟨D,l⟩ := b.exists_bound_of_continuous (dir_d e s).continuous
  obtain ⟨E,m⟩ := c.exists_bound_of_continuous
    ((j.clm_apply continuous_const).clm_apply continuous_const)
  have p := (norm_nonneg _).trans (l 0)
  have q := (norm_nonneg _).trans (m 0)
  refine ⟨D+E,add_nonneg p q,fun k x => ?_⟩
  let R := radius k • ContinuousLinearMap.id ℝ (Config n)
  have t := dir_comp e x R (p := fun y => radius k • y)
    (fun _ => R.hasFDerivAt) (s.differentiable (by decide))
  have y := dd_comp e d x R (p := fun y => radius k • y) (fun _ => R.hasFDerivAt)
    (by fun_prop) s
  have v := l (radius k • x)
  have w := m (radius k • x)
  rw [Real.norm_eq_abs] at v w
  unfold cutoff
  rw [t,y]
  simp only [dir,dd,R,_root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul,abs_mul,abs_of_pos (radius_pos k)] at v w ⊢
  constructor
  · exact mul_le_mul_of_nonneg_left (v.trans (le_add_of_nonneg_right q)) (radius_pos k).le
  · exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (radius_sizes.range k).2).trans
        (w.trans (le_add_of_nonneg_left p))) (radius_pos k).le

end KacLandau.Hierarchy.Exchange
end
