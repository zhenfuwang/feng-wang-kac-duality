import KacLandau.HierarchyDirectTime

/-! # The second-order identity on a time ramp -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}

namespace Dense
variable {u g : ℝ → Config n → ℝ} {ψ : Config n → ℝ}
    {B : Index n → Index n → ℝ → Config n → ℝ}

def scalar (u g : ℝ → Config n → ℝ) (r : ℝ) (z : ℝ × Config n) :=
  u z.1 z.2 + (z.1-r) * g z.1 z.2

def matrix (B : Index n → Index n → ℝ → Config n → ℝ)
    (u : ℝ → Config n → ℝ) (r : ℝ) (i j : Index n) (z : ℝ × Config n) :=
  (z.1-r) * (B i j z.1 z.2 * u z.1 z.2)

theorem ramp_iff (p : LocalField T u) (q : LocalField T g)
    (b : ∀ i j, LocalField T (fun t x => B i j t x * u t x))
    (hr : r ∈ Ioo 0 T) (d : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ) :
    (∫ t in r..T, ∫ x, u t x * ψ x) =
      (T-r)*0 - ∫ t in r..T, (t-r) * action basisAt (fun i j => B i j t) 0 (g t) (u t) ψ ↔
    equation (strip n r T) basisAt (scalar u g r) (matrix B u r) ψ := by
  have x := apply_eq p hr.1 d.continuous c
  have y := weighted q hr.1 d.continuous c
  have j (i l : Index n) := dd_test d c (basisAt i) (basisAt l)
  have z (i l) := weighted (b i l) hr.1 (j i l).1 (j i l).2
  have k (i) := integrable_finsetSum Finset.univ (fun l _ => (z i l).1.integrable)
  have e : applyTest (strip n r T) (scalar u g r) ψ =
      (∫ t in Ioc r T, ∫ a, u t a * ψ a) + ∫ t in Ioc r T, (t-r) * ∫ a, g t a * ψ a := by
    rw [← x.2,← y.2]
    have a := (mass p hr.1).int d.continuous c
    have l := (mass (weight q r) hr.1).int d.continuous c
    simp only [applyTest,scalar,add_mul]
    exact integral_add a l
  have l (i j) : applyTest (strip n r T) (matrix B u r i j) (dd (basisAt i) (basisAt j) ψ) =
      ∫ t in Ioc r T, (t-r) * ∫ a, B i j t a * u t a * dd (basisAt i) (basisAt j) ψ a :=
    (z i j).2
  simp only [intervalIntegral.integral_of_le hr.2.le,action,Pi.zero_apply,zero_mul,
    integral_zero,add_zero,mul_zero,zero_sub,mul_sub,Finset.mul_sum,equation,e,l]
  rw [integral_sub y.1.integrable (integrable_finsetSum _ (fun i _ => k i)),
    integral_finsetSum _ (fun i _ => k i)]
  simp only [integral_finsetSum _ (fun l _ => (z _ l).1.integrable)]
  constructor <;> intro a <;> linarith only [a]

theorem extend_ramp (p : LocalField T u) (q : LocalField T g)
    (b : ∀ i j, LocalField T (fun t x => B i j t x * u t x))
    (hr : r ∈ Ioo 0 T) (d : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ)
    (o : ∀ m (y : Config n), let φ := fun x => K m (x-y)
      (∫ t in r..T, ∫ x, u t x * φ x) =
        (T-r)*0 - ∫ t in r..T, (t-r) * action basisAt (fun i j => B i j t) 0 (g t) (u t) φ) :
    (∫ t in r..T, ∫ x, u t x * ψ x) =
      (T-r)*0 - ∫ t in r..T, (t-r) * action basisAt (fun i j => B i j t) 0 (g t) (u t) ψ := by
  rw [ramp_iff p q b hr d c]
  refine extend (mass (loc_sum p (weight q r)) hr.1)
    (fun i j => mass (weight (b i j) r) hr.1) basisAt d c ?_
  intro m y
  exact (ramp_iff p q b hr ((smooth m).comp (contDiff_id.sub contDiff_const))
    ((compact m).comp_homeomorph (Homeomorph.subRight y))).mp (o m y)

end Dense

end KacLandau.Hierarchy.Exchange.Physical
end
