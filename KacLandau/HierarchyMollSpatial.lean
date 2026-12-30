import KacLandau.HierarchyMollKernel

/-! # The local elliptic estimate for a smooth flux

Write the smoothed backward equation as a negative divergence plus
a scalar source. Completing the square controls the flux remainder.
The estimate will be applied to a compactly localized field.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root

variable {n : ℕ} {ι : Type} [Fintype ι] {κ : ℝ}
    {U G : Config n → ℝ} {A : ι → ι → Config n → ℝ}
    {P R : ι → Config n → ℝ}

def Elliptic (κ : ℝ) (A : ι → ι → Config n → ℝ) :=
  ∀ x, ∀ d : ι → ℝ, κ * (∑ i, (d i)^2) ≤ ∑ i, d i * ∑ j, A i j x * d j

def dissipation (e : ι → Config n) (U : Config n → ℝ) :=
  ∑ i, square (dir (e i) U)

def source (e : ι → Config n) (P : ι → Config n → ℝ) (G : Config n → ℝ)
    (x : Config n) := G x - ∑ i, dir (e i) (P i) x

theorem dir_cont (e : Config n) (d : ContDiff ℝ 1 U) : Continuous (dir e U) :=
  (d.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem source_cont (e : ι → Config n) (g : Continuous G)
    (p : ∀ i, ContDiff ℝ 1 (P i)) : Continuous (source e P G) :=
  g.sub (continuous_finsetSum _ fun i _ => dir_cont _ (p i))

theorem parts (e : Config n) (d : ContDiff ℝ 1 U) (k : HasCompactSupport U)
    (g : ContDiff ℝ 1 G) :
    (∫ x, U x * dir e G x) = -∫ x, dir e U x * G x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
    (((dir_cont e d).mul g.continuous).integrable_of_hasCompactSupport (dir_compact e k).mul_right)
    ((d.continuous.mul (dir_cont e g)).integrable_of_hasCompactSupport k.mul_right)
    ((d.continuous.mul g.continuous).integrable_of_hasCompactSupport k.mul_right)
    (fun x _ => d.differentiable one_ne_zero x) (fun x _ => g.differentiable one_ne_zero x)

theorem parts_source (e : ι → Config n) (d : ContDiff ℝ 1 U) (k : HasCompactSupport U)
    (g : Continuous G) (p : ∀ i, ContDiff ℝ 1 (P i)) :
    (∫ x, U x * source e P G x) =
      (∫ x, U x * G x) + ∑ i, ∫ x, dir (e i) U x * P i x := by
  have j (i) : Integrable (fun x => U x * dir (e i) (P i) x) :=
    (d.continuous.mul (dir_cont _ (p i))).integrable_of_hasCompactSupport k.mul_right
  simp only [source,mul_sub,Finset.mul_sum]
  rw [integral_sub (f := fun x => U x * G x) ((d.continuous.mul g).integrable_of_hasCompactSupport k.mul_right)
    (integrable_finsetSum Finset.univ fun i _ => j i),integral_finsetSum Finset.univ fun i _ => j i]
  simp only [parts _ d k (p _),Finset.sum_neg_distrib,sub_neg_eq_add]

private theorem complete_square {x y z : ι → ℝ} {a b : ℝ} (kp : 0 ≤ κ)
    (h : κ * (∑ i, (x i)^2) ≤ ∑ i, x i * (y i - z i)) :
    κ^2 * (∑ i, (x i)^2) ≤
      2*κ * (a*b + ∑ i, x i * y i) + (∑ i, (z i)^2) + κ*(a^2+b^2) := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show 2*κ * (x i * z i) ≥ -(κ^2*x i ^ 2) - z i ^ 2 by
      nlinarith [sq_nonneg (κ*x i + z i)])
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at r
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linarith only [r,mul_le_mul_of_nonneg_left h kp,mul_nonneg kp (sq_nonneg (a+b))]

theorem spatial (e : ι → Config n) (d : ContDiff ℝ 1 U) (k : HasCompactSupport U)
    (g : Continuous G) (l : MemLp G 2 volume) (p : ∀ i, ContDiff ℝ 1 (P i))
    (kp : 0 ≤ κ) (ell : Elliptic κ A)
    (t : ∀ i x, P i x - R i x = ∑ j, A i j x * dir (e j) U x)
    (r : ∀ i, MemLp (R i) 2 volume) :
    κ^2 * dissipation e U ≤
      2*κ * (∫ x, U x * source e P G x) + (∑ i, square (R i)) +
      κ*(square U + square G) := by
  have j (i) : Integrable (fun x => dir (e i) U x * P i x) :=
    ((dir_cont (e i) d).mul (p i).continuous).integrable_of_hasCompactSupport
      (dir_compact (e i) k).mul_right
  have b (i : ι) : Integrable (fun x => dir (e i) U x ^ 2) :=
    ((dir_cont (e i) d).memLp_of_hasCompactSupport (dir_compact (e i) k)).integrable_sq
  have q : Integrable (fun x => U x ^ 2) :=
    (d.continuous.memLp_of_hasCompactSupport k).integrable_sq
  have v : Integrable (fun x => U x * G x) :=
    (d.continuous.mul g).integrable_of_hasCompactSupport k.mul_right
  let I (x : Config n) := U x * G x + ∑ i, dir (e i) U x * P i x
  let J (x : Config n) := ∑ i, (R i x)^2
  let K (x : Config n) := U x^2 + G x^2
  have vi : Integrable I := v.add (integrable_finsetSum Finset.univ fun i _ => j i)
  have vj : Integrable J := integrable_finsetSum Finset.univ fun i _ => (r i).integrable_sq
  have vk : Integrable K := q.add l.integrable_sq
  have z : (∫ x, κ^2 * ∑ i, dir (e i) U x ^ 2) ≤ ∫ x, 2*κ*I x + J x + κ*K x := by
    refine integral_mono (f := fun x => κ^2 * ∑ i, dir (e i) U x ^ 2)
      (g := fun x => 2*κ*I x + J x + κ*K x)
      ((integrable_finsetSum Finset.univ fun i _ => b i).const_mul (κ^2))
      (((vi.const_mul (2*κ)).add vj).add (vk.const_mul κ)) ?_
    intro x
    refine complete_square (x := fun i => dir (e i) U x) (y := fun i => P i x)
      (z := fun i => R i x) (a := U x) (b := G x) kp ?_
    simp only [t]
    exact ell x (fun j => dir (e j) U x)
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => b i),
    integral_add (f := fun x => 2*κ*I x + J x) ((vi.const_mul (2*κ)).add vj) (vk.const_mul κ),
    integral_add (vi.const_mul (2*κ)) vj,integral_const_mul,integral_const_mul] at z
  unfold I J K at z
  rw [integral_add v (integrable_finsetSum Finset.univ fun i _ => j i),
    integral_finsetSum Finset.univ (fun i _ => j i),integral_finsetSum Finset.univ (fun i _ => (r i).integrable_sq),
    integral_add q l.integrable_sq] at z
  rw [parts_source e d k g p]
  exact z

end KacLandau.Hierarchy.Bridge.Moll
end
