import KacLandau.HierarchyMollSpatial

/-! # Uniform gradient bound for the double-divergence form

The only derivatives used to define the regularized equation act on
the compact smoothing kernel. The Lipschitz constant of the coefficient
is independent of the regularization scale.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root

variable {n : ℕ} {ι : Type} [Fintype ι] {κ : ℝ} {C : ℝ≥0}
    {u G : Config n → ℝ} {A : ι → ι → Config n → ℝ}
    {F : ι → Config n → ℝ}

def flux (e : ι → Config n) (m : ℕ) (A : ι → ι → Config n → ℝ)
    (F : ι → Config n → ℝ) (u : Config n → ℝ) (i : ι) (x : Config n) :=
  (∑ j, dir (e j) (mollify m (fun y => A i j y * u y)) x) - mollify m (F i) x

def error (e : ι → Config n) (m : ℕ) (A : ι → ι → Config n → ℝ)
    (F : ι → Config n → ℝ) (u : Config n → ℝ) (i : ι) (x : Config n) :=
  (∑ j, comm (e j) m (A i j) u x) - mollify m (F i) x

def rhs (e : ι → Config n) (m : ℕ) (A : ι → ι → Config n → ℝ)
    (F : ι → Config n → ℝ) (G u : Config n → ℝ) :=
  source e (flux e m A F u) (mollify m G)

theorem flux_diff (e : ι → Config n) (m : ℕ)
    (a : ∀ i j, Integrable (fun y => A i j y * u y)) (f : ∀ i, Integrable (F i)) (i : ι) :
    ContDiff ℝ 1 (flux e m A F u i) :=
  (ContDiff.sum (s := Finset.univ)
    (f := fun j => dir (e j) (mollify m (fun y => A i j y * u y)))
    fun j _ => dir_d _ (moll_two m (a i j))).sub (smooth m (f i))

theorem flux_error (e : ι → Config n) (m : ℕ) (A : ι → ι → Config n → ℝ)
    (F : ι → Config n → ℝ) (u : Config n → ℝ) (i : ι) (x : Config n) :
    flux e m A F u i x - error e m A F u i x =
      ∑ j, A i j x * dir (e j) (mollify m u) x := by
  simp only [flux,error,comm,Finset.sum_sub_distrib]
  ring

theorem sum_estimate (H : ι → Config n → ℝ) (h : ∀ i, MemLp (H i) 2 volume)
    (l : MemLp G 2 volume) :
    MemLp (fun x => (∑ i, H i x) - G x) 2 volume ∧
    square (fun x => (∑ i, H i x) - G x) ≤
      2 * ((Fintype.card ι : ℝ) * ∑ i, square (H i)) + 2 * square G := by
  have z := (memLp_finsetSum Finset.univ (f := H) (fun i _ => h i)).sub l
  have b (x : Config n) : ((∑ i, H i x) - G x)^2 ≤
      (2 * (Fintype.card ι : ℝ)) * (∑ i, (H i x)^2) + 2 * G x ^ 2 := by
    have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => H i x)
    simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at s
    linarith only [s,sq_nonneg ((∑ i, H i x) + G x)]
  have w : Integrable (fun x => ((∑ i, H i x) - G x)^2) := z.integrable_sq
  have j : Integrable (fun x => ∑ i, (H i x)^2) :=
    integrable_finsetSum Finset.univ fun i _ => (h i).integrable_sq
  refine ⟨z,(integral_mono w ((j.const_mul (2 * (Fintype.card ι : ℝ))).add
    (l.integrable_sq.const_mul 2)) b).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (j.const_mul (2 * (Fintype.card ι : ℝ))) (l.integrable_sq.const_mul 2),
    integral_const_mul,integral_const_mul,integral_finsetSum Finset.univ (fun i _ => (h i).integrable_sq),
    mul_assoc]
  rfl

def allowance (e : ι → Config n) (C : ℝ≥0) (F : ι → Config n → ℝ) (u : Config n → ℝ) (i : ι) :=
  2 * ((Fintype.card ι : ℝ) * ∑ j, commConstant C (e j) * square u) + 2 * square (F i)

theorem error_bound (e : ι → Config n) (m : ℕ) (i : Integrable u) (p : MemLp u 2 volume)
    (a : ∀ i j, Integrable (fun y => A i j y * u y)) (h : ∀ i j, LipschitzWith C (A i j))
    (f : ∀ i, Integrable (F i)) (k : ∀ i, MemLp (F i) 2 volume) (r : ι) :
    MemLp (error e m A F u r) 2 volume ∧
    square (error e m A F u r) ≤ allowance e C F u r := by
  have j (s) := comm_bound (e s) m i p (a r s) (h r s)
  have b := moll_bound_sq m (f r) (k r)
  have l := sum_estimate (fun s => comm (e s) m (A r s) u) (fun s => (j s).1) b.1
  refine ⟨l.1,l.2.trans ?_⟩
  unfold allowance
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (j s).2) (by positivity))
    (by norm_num)) (mul_le_mul_of_nonneg_left b.2 (by norm_num))

def budget (e : ι → Config n) (C : ℝ≥0) (κ : ℝ) (F : ι → Config n → ℝ)
    (G u : Config n → ℝ) :=
  (∑ i, allowance e C F u i) + κ * (square u + square G)

theorem estimate (e : ι → Config n) (m : ℕ) (i : Integrable u) (p : MemLp u 2 volume)
    (b : HasCompactSupport u) (a : ∀ i j, Integrable (fun y => A i j y * u y))
    (h : ∀ i j, LipschitzWith C (A i j)) (kp : 0 ≤ κ) (ell : Elliptic κ A)
    (f : ∀ i, Integrable (F i)) (k : ∀ i, MemLp (F i) 2 volume)
    (g : Integrable G) (l : MemLp G 2 volume) :
    κ^2 * dissipation e (mollify m u) ≤
      2*κ * (∫ x, mollify m u x * rhs e m A F G u x) + budget e C κ F G u := by
  have z := error_bound e m i p a h f k
  have y := moll_bound_sq m g l
  have q : HasCompactSupport (mollify m u) := b.convolution _ (kernel_compact m)
  refine (spatial e (smooth m i) q (smooth m g).continuous y.1 (flux_diff e m a f)
    kp ell (flux_error e m A F u) (fun r => (z r).1)).trans ?_
  rw [add_assoc]
  exact add_le_add_right (add_le_add (Finset.sum_le_sum fun r _ => (z r).2)
    (mul_le_mul_of_nonneg_left (add_le_add (moll_bound_sq m i p).2 y.2) kp)) _

end KacLandau.Hierarchy.Bridge.Moll
end
