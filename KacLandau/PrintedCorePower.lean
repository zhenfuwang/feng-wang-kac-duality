import KacLandau.PrintedDataMollifier
import KacLandau.PrintedPacket

/-! # Relative derivative bounds for powers of a smooth compactly supported kernel -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
namespace KacLandau.Appendix.Printed.Core

variable {f : Velocity → ℝ}

def D : List Axis → (Velocity → ℝ) → Velocity → ℝ :=
  List.rec (motive := fun _ => (Velocity → ℝ) → Velocity → ℝ)
    (fun g => g) (fun i _ prev g => dx i (prev g))

theorem D_cons (i : Axis) (l : List Axis) (g : Velocity → ℝ) :
    D (i :: l) g = dx i (D l g) := rfl

theorem smooth_dx (h : ContDiff ℝ ∞ f) (i : Axis) : ContDiff ℝ ∞ (dx i f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_D (h : ContDiff ℝ ∞ f) (l) : ContDiff ℝ ∞ (D l f) := by
  induction l with
  | nil => exact h
  | cons i l a => exact smooth_dx a i

theorem compact_D (h : HasCompactSupport f) (l) : HasCompactSupport (D l f) := by
  induction l with
  | nil => exact h
  | cons i l a => exact a.fderiv_apply ℝ (basis i)

theorem D_scale (a : ℝ) (h : ContDiff ℝ ∞ f) (l) :
    D l (fun x => a * f x) = fun x => a * D l f x := by
  induction l with
  | nil => rfl
  | cons i l r =>
    rw [D_cons,r,D_cons]
    exact funext fun x => dx_const_mul _ _ _ ((smooth_D h l).differentiable (by simp))

private theorem factor_step {g : Velocity → ℝ} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (i : Axis) (n : ℕ) :
    dx i (fun x => f x ^ (n+1) * g x) =
      fun x => f x ^ n * (f x * dx i g x + g x * ((n:ℝ)+1) * dx i f x) := by
  funext x
  rw [dx_mul _ _ ((a.pow _).differentiable (by simp)) (b.differentiable (by simp))]
  simp only [dx,dir,fderiv_fun_pow _ (a.differentiable (by simp) x),Nat.add_sub_cancel,
    _root_.smul_apply,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  rw [pow_succ]
  ring

/-- Only one power of the bump is lost per Cartesian derivative. -/
private theorem factor (a : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    (m : ℕ) (l : List Axis) (b : l.length ≤ m) :
    ∃ g : Velocity → ℝ, ContDiff ℝ ∞ g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧
      D l (fun x => f x ^ m) = fun x => f x ^ (m-l.length) * g x := by
  induction l with
  | nil => exact ⟨fun _ => 1,contDiff_const,⟨1,fun _ => by simp⟩,by simp [D]⟩
  | cons i l u =>
    simp only [List.length_cons] at b
    obtain ⟨g,d,_,e⟩ := u (by omega)
    let n := m - (l.length+1)
    let G (x : Velocity) := f x * dx i g x + g x * ((n:ℝ)+1) * dx i f x
    have c : ContDiff ℝ ∞ G := (a.mul (smooth_dx d i)).add
      ((d.mul contDiff_const).mul (smooth_dx a i))
    have r : HasCompactSupport G := k.mul_right.add (k.fderiv_apply ℝ (basis i)).mul_left
    refine ⟨G,c,r.exists_bound_of_continuous c.continuous,?_⟩
    rw [D_cons,e,show m-l.length = n+1 by unfold n; omega,factor_step a d i n]
    rfl

private theorem finite_indices (m : ℕ) : {l : List Axis | l.length ≤ m}.Finite := by
  induction m with
  | zero => simp
  | succ n h =>
    apply ((finite_singleton ([] : List Axis)).union
      (((finite_univ (α := Axis)).prod h).image (fun q => q.1 :: q.2))).subset
    rintro (_|⟨i,l⟩) u
    · exact Or.inl rfl
    exact Or.inr ⟨(i,l),⟨mem_univ _,Nat.le_of_succ_le_succ u⟩,rfl⟩

private theorem product_le {a ρ : ℝ} (p : 0 ≤ a) (q : 0 ≤ ρ)
    {j m : ℕ} (b : j ≤ m) :
    ρ^j * a^(m-j) ≤ a^m + ρ^m := by
  rcases le_total a ρ with l|l
  · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p l (m-j)) (pow_nonneg q j)) ?_
    rw [← pow_add,Nat.add_sub_of_le b]
    exact le_add_of_nonneg_left (pow_nonneg p m)
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q l j) (pow_nonneg p (m-j))) ?_
  rw [← pow_add,Nat.add_sub_of_le b]
  exact le_add_of_nonneg_right (pow_nonneg q m)

theorem power_bounds (a : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    (n : ∀ x, 0 ≤ f x) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ l : List Axis, l.length ≤ m → ∀ ρ : ℝ, 0 ≤ ρ → ∀ x,
      ρ^l.length * |D l (fun y => f y ^ m) x| ≤ C * (f x ^ m + ρ^m) := by
  choose! g _ h e using fun l b => factor a k m l b
  choose! B r using h
  obtain ⟨M,t⟩ := ((finite_indices m).image B).bddAbove
  refine ⟨max 1 M,le_max_left _ _,fun l b ρ q x => ?_⟩
  rw [e l b,abs_mul,abs_of_nonneg (pow_nonneg (n x) _),← mul_assoc,mul_comm (max 1 M)]
  exact mul_le_mul (product_le (n x) q b)
    ((r l b x).trans ((t (mem_image_of_mem _ b)).trans (le_max_right _ _)))
    (abs_nonneg _) (add_nonneg (pow_nonneg (n x) _) (pow_nonneg q _))

end KacLandau.Appendix.Printed.Core
end
