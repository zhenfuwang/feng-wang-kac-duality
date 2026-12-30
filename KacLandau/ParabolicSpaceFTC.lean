import KacLandau.ParabolicSpaceRay
import KacLandau.ParabolicSpaceExpansion

/-! # One-dimensional integration by parts on translated rays -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {η : ℝ → ℝ} {m : ℕ}

structure Profile (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  stop : η =ᶠ[𝓝 1] fun _ => 0

theorem Profile.der (h : Profile η) : Profile (deriv η) := by
  refine ⟨by
    exact ((h.smooth.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := (1:ℝ)))),?_⟩
  exact h.stop.deriv.trans (by simp)

def timesCoord (g : Config n → ℝ) (i : Index n) (y : Config n) :=
  g y * coord i y

theorem CoreTest.coord (h : CoreTest g) (i : Index n) : CoreTest (timesCoord g i) :=
  ⟨h.smooth.mul (MaxwellMolecules.coord i).contDiff,h.compact.mul_right⟩

theorem CoreTest.line (p : CoreTest u) (x y : Config n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u (x+t • y))
      (∑ i, MaxwellMolecules.coord i y * dir (unit i) u (x+t • y)) t := by
  have e := ((hasDerivAt_id' t).smul_const y).const_add x
  have q := (p.diff _).hasFDerivAt.comp_hasDerivAt t e
  simp only [one_smul] at q
  unfold dir
  rw [← first_expansion y (fderiv ℝ u (x+t • y))]
  exact q

theorem ray_parts (k m : ℕ) (a : ℝ)
    (e : ∀ t, HasDerivAt (fun s : ℝ => s ^ k) (a * t^m) t)
    (h : Profile η) (c : CoreTest g) (p : CoreTest u) (x : Config n) :
    a * ray m η g u x + ray k (deriv η) g u x +
      (∑ i, ray k η (timesCoord g i) (dir (unit i) u) x) =
      -((0:ℝ)^k * η 0 * (∫ y, g y) * u x) := by
  let S (y : Config n) (t : ℝ) := a * line m η g u x y t + line k (deriv η) g u x y t
  let R (i : Index n) := line k η (timesCoord g i) (dir (unit i) u) x
  have b (y) (t) : HasDerivAt (line k η g u x y) (S y t + ∑ i, R i y t) t := by
    have d := (((e t).mul ((h.smooth.differentiable (by simp)) t).hasDerivAt).mul_const
      (g y)).mul (p.line x y t)
    convert! d using 1
    simp only [S,R,line,timesCoord,Finset.mul_sum,Pi.mul_apply]
    rw [show a * (t^m * η t * g y * u (x+t • y)) + t^k * deriv η t * g y * u (x+t • y) =
        (a * t^m * η t + t^k * deriv η t) * g y * u (x+t • y) by ring]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have f := line_int m h.smooth.continuous c p x
  have d := line_int k h.der.smooth.continuous c p x
  have q (i) := line_int k h.smooth.continuous (c.coord i) (p.der (unit i)) x
  have j {η : ℝ → ℝ} {u g : Config n → ℝ} (y) (l : ℕ) (z : Profile η) (b : CoreTest g) (r : CoreTest u) :
      Continuous (line l η g u x y) :=
    (line_cont l z.smooth.continuous b r x).comp (continuous_const.prodMk continuous_id)
  have z (y) : (∫ t in Ioc 0 1, (S y t + ∑ i, R i y t)) =
      -((0:ℝ)^k * η 0 * g y * u x) := by
    have s : Continuous (S y) := ((j y _ h c p).const_mul a).add (j y _ h.der c p)
    have r : Continuous (fun t => ∑ i, R i y t) := continuous_finsetSum _
      fun i _ => j y _ h (c.coord i) (p.der _)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (j y _ h c p).continuousOn (fun t _ => b y t)
        ((s.add r).intervalIntegrable _ _)]
    simp [line,h.stop.eq_of_nhds]
  unfold ray
  erw [← integral_const_mul,← integral_add (f.integral_prod_left.const_mul a) d.integral_prod_left,
    ← integral_finsetSum _ (fun i _ => (q i).integral_prod_left),
    ← integral_add ((f.integral_prod_left.const_mul a).add d.integral_prod_left)
      (integrable_finsetSum _ (fun i _ => (q i).integral_prod_left)),
    ← integral_const_mul,← integral_mul_const,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have l (i) := (j y k h (c.coord i) (p.der (unit i))).integrableOn_Ioc (μ := volume) (a := 0) (b := 1)
  have r := (j y m h c p).integrableOn_Ioc (μ := volume) (a := 0) (b := 1)
  have t := (j y k h.der c p).integrableOn_Ioc (μ := volume) (a := 0) (b := 1)
  have v := z y
  unfold S R at v
  erw [integral_add ((r.const_mul a).add t) (integrable_finsetSum _ (fun i _ => l i)),
    integral_add' (r.const_mul a) t,integral_finsetSum _ (fun i _ => l i),
    integral_const_mul] at v
  exact v

end KacLandau.Parabolic.Interior
end
