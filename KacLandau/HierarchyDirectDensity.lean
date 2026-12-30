import KacLandau.HierarchyDirectAverage

/-! # Product tests determine all compact second-order distributional identities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense
open ContinuousLinearMap

variable {μ : Measure (ℝ × Config n)} [SFinite μ] {ι : Type} [Fintype ι]
  {U : ℝ × Config n → ℝ} {B : ι → ι → ℝ × Config n → ℝ}
  {ψ : Config n → ℝ}

def equation (μ : Measure (ℝ × Config n)) (e : ι → Config n)
    (U : ℝ × Config n → ℝ) (B : ι → ι → ℝ × Config n → ℝ) (ψ : Config n → ℝ) :=
  applyTest μ U ψ = ∑ i, ∑ j, applyTest μ (B i j) (dd (e i) (e j) ψ)

theorem translated (p : LocalMass μ U) (q : ∀ i j, LocalMass μ (B i j)) (e : ι → Config n)
    (s : Continuous ψ) (c : HasCompactSupport ψ) (m : ℕ)
    (h : ∀ y, equation μ e U B (fun x => K m (x-y))) :
    equation μ e U B (ψ ⋆[mul ℝ ℝ] K m) := by
  have d := smooth (n := n) m
  have k := compact (n := n) m
  have b (i j) := dd_test d k (e i) (e j)
  have a (i j) := transpose (q i j) s c (b i j).1 (b i j).2
  unfold equation at *
  rw [← (transpose p s c d.continuous k).2]
  simp only [h,dd_shift,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (a i j).1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (a i j).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessian _ _ (s.integrable_of_hasCompactSupport c) d k]
  exact (a i j).2

theorem extend (p : LocalMass μ U) (q : ∀ i j, LocalMass μ (B i j)) (e : ι → Config n)
    (s : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ)
    (h : ∀ m y, equation μ e U B (fun x => K m (x-y))) :
    equation μ e U B ψ := by
  have a := approx p s.continuous c
  have b (i j) := dd_test s c (e i) (e j)
  refine tendsto_nhds_unique a (Tendsto.congr' ?_ (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => approx (q i j) (b i j).1 (b i j).2))
  filter_upwards with m
  have z := translated p q e s.continuous c m (h m)
  unfold equation at z
  rw [comm] at z
  simp only [hessian _ ψ (pdf m n).int s c] at z
  exact z.symm

end Dense

end KacLandau.Hierarchy.Exchange.Physical
end
