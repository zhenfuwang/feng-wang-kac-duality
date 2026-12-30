import KacLandau.ParabolicSpaceLocal
import KacLandau.ParabolicSpaceEmbedding
import KacLandau.BarrierWeak

/-! # Compatible representatives and the classical spatial equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

def Nearby (k : ℕ) (u : Config n → ℝ) :=
  ∀ θ, CoreTest θ → Order (degree n + 1 + k) (fun x => θ x * u x)

theorem shell_test (n m : ℕ) : CoreTest (shellCut m : Config n → ℝ) :=
  ⟨(shellBump m).contDiff.comp energy_smooth,shellCut_support _⟩

theorem shell_near (x : Config n) : ∃ m, (shellCut m : Config n → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨m,l⟩ := exists_nat_gt (energy x)
  refine ⟨m,?_⟩
  filter_upwards [(energy_smooth.continuous.continuousAt (x := x)).eventually
    (gt_mem_nhds l)] with y hy
  refine (shellBump m).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact (show energy y < (m:ℝ) from hy).le.trans (le_add_of_nonneg_right zero_le_one)

def valueAt (u : Config n → ℝ) (x : Config n) :=
  precise (fun y => shellCut (shellCut_one x).choose y * u y) x

theorem Nearby.ae (h : Nearby 0 u) : valueAt u =ᵐ[volume] u := by
  filter_upwards [ae_all_iff.mpr (fun j => precise_ae (h _ (shell_test n j)))] with x hx
  unfold valueAt
  rw [hx,(shellCut_one x).choose_spec,one_mul]

theorem Nearby.product (h : Nearby 0 u) (d : CoreTest θ) :
    (fun x => θ x * valueAt u x) = precise (fun x => θ x * u x) := by
  have a (φ : Config n → ℝ) (r : CoreTest φ) : Continuous (precise (fun x => φ x * u x)) :=
    (precise_smooth 0 (h _ r)).continuous
  funext x
  let m := (shellCut_one x).choose
  have e := shell_test n m
  have q : (fun y => θ y * precise (fun z => shellCut m z * u z) y) =
      fun y => shellCut m y * precise (fun z => θ z * u z) y := by
    refine (Continuous.ae_eq_iff_eq volume (d.smooth.continuous.mul (a _ e))
      (e.smooth.continuous.mul (a _ d))).mp ?_
    filter_upwards [precise_ae (h _ d),precise_ae (h _ e)] with y g k
    simp only [Pi.mul_apply,g,k,mul_left_comm]
  exact (congrFun q x).trans (by dsimp only [m]; rw [(shellCut_one x).choose_spec,one_mul])

theorem Nearby.regular (h : Nearby 0 u) (j : Nearby k u) : ContDiff ℝ k (valueAt u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨m,b⟩ := shell_near x
  have r := precise_smooth k (j _ (shell_test _ m))
  rw [← h.product (shell_test _ _)] at r
  refine r.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [b] with y hy
  rw [hy,one_mul]

variable {V : ℕ → ℝ → Space (Config n)} {t : ℝ}
variable (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (pw : Powers (regularized γ ε χ n) V) (ht : 0 < t)
include p c nn pw ht

theorem nearby (r k : ℕ) : Nearby k (V r t) :=
  fun _ d => spatial_orders p c nn pw ht _ _ d

theorem spatial_smooth (r : ℕ) : ContDiff ℝ ∞ (valueAt (V r t)) :=
  contDiff_infty.mpr fun k => (nearby p c nn pw ht r 0).regular
    (nearby p c nn pw ht r k)

theorem classical_space (r : ℕ) : regularized γ ε χ n (valueAt (V r t)) =
    valueAt (V (r+1) t) := by
  have d := spatial_smooth p c nn pw ht
  have e (φ) (a : CoreTest φ) :
      (∫ x, regularized γ ε χ n (valueAt (V r t)) x * φ x) =
      ∫ x, valueAt (V (r+1) t) x * φ x := by
    simp_rw [mul_comm (regularized _ _ _ _ _ _)]
    rw [regularized_symmetry (fun l => (c l).continuous)
      a.two ((d r).of_le (by simp)) a.compact]
    refine Eq.trans ?_ ((pw r t ht _ a.smooth a.compact).symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [(nearby p c nn pw ht r 0).ae] with x hx
      rw [hx,mul_comm]
    · exact integral_congr_ae ((nearby p c nn pw ht (r+1) 0).ae.symm.mono
        fun x hx => congrArg (· * φ x) hx)
  funext x
  refine tendsto_nhds_unique
    (pt (regularized_all c (d r)).continuous x)
    ((pt (d (r+1)).continuous x).congr fun m => ?_)
  simp only [mollify,MeasureTheory.convolution_mul]
  exact (e _ (translate_test m x)).symm

end KacLandau.Parabolic.Interior
end
