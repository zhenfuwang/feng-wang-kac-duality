import KacLandau.PrintedBase

/-! # Product and scaling estimates for directional derivatives -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open MaxwellMolecules

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {D : ι → E} {f g : E → ℝ} {A B : ℝ}

theorem dir_inf (d : ContDiff ℝ ∞ f) (u : E) : ContDiff ℝ ∞ (dir u f) :=
  (d.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def Ctrl (D : ι → E) (A : ℝ) : ℕ → (E → ℝ) → Prop :=
  Nat.rec (motive := fun _ => (E → ℝ) → Prop)
    (fun f => ∀ x, |f x| ≤ A)
    (fun _ prev f => prev f ∧ ∀ i, prev (dir (D i) f))


variable {n : ℕ}

theorem Ctrl.mono (h : Ctrl D A n f) (e : A ≤ B) :
    Ctrl D B n f := by
  induction n generalizing f with
  | zero => exact fun x => (h x).trans e
  | succ n ih => exact ⟨ih h.1,fun i => ih (h.2 i)⟩

theorem Ctrl.add (h : Ctrl D A n f) (k : Ctrl D B n g) (d : ContDiff ℝ ∞ f) (e : ContDiff ℝ ∞ g) : Ctrl D (A+B) n (fun x => f x + g x) := by
  induction n generalizing f g A B with
  | zero =>
    intro x
    exact (abs_add_le _ _).trans (add_le_add (h x) (k x))
  | succ n ih =>
    refine ⟨ih h.1 k.1 d e,fun i => ?_⟩
    rw [show dir (D i) (fun x => f x + g x) =
      fun x => dir (D i) f x + dir (D i) g x from funext fun x => by
        exact dir_add _ _ (d.differentiable (by simp)) (e.differentiable (by simp))]
    exact ih (h.2 i) (k.2 i) (dir_inf d _) (dir_inf e _)

theorem Ctrl.mul (d : ContDiff ℝ ∞ f) (e : ContDiff ℝ ∞ g) (a : 0 ≤ A) (b : 0 ≤ B)
    (h : Ctrl D A n f) (k : Ctrl D B n g) : Ctrl D (2^n*A*B) n (fun x => f x * g x) := by
  induction n generalizing f g A B with
  | zero =>
    intro x
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul (h x) (k x) (abs_nonneg _) a
  | succ n ih =>
    refine ⟨Ctrl.mono (ih d e a b h.1 k.1) (by rw [pow_succ]; nlinarith [show 0 ≤ 2^n*A*B by positivity]), fun i => ?_⟩
    have u := dir_inf d (D i)
    have v := dir_inf e (D i)

    rw [show dir (D i) (fun x => f x * g x) =
      fun x => f x * dir (D i) g x + g x * dir (D i) f x from funext fun x =>
        dir_mul _ _ (d.differentiable (by simp)) (e.differentiable (by simp)),
      show 2^(n+1)*A*B = 2^n*A*B + 2^n*B*A by ring]
    exact (ih d v a b h.1 (k.2 i)).add (ih e u b a k.1 (h.2 i)) (d.mul v) (e.mul u)

theorem Ctrl.const (c : ℝ) (b : |c| ≤ A) : Ctrl D A n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ => b
  | succ n ih =>
    refine ⟨ih c b,fun i => ?_⟩
    rw [show dir (D i) (fun _ : E => c) = fun _ => 0 by funext x; simp [dir]]
    exact ih 0 (by simpa using (abs_nonneg _).trans b)

theorem Ctrl.scale (h : Ctrl D A n f) (d : ContDiff ℝ ∞ f) {c : ℝ} (a : |c| ≤ 1) :
    Ctrl D A n (fun x => c * f x) := by
  induction n generalizing f with
  | zero =>
    intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a).trans (h x)
  | succ n ih =>
    refine ⟨ih h.1 d,fun i => ?_⟩
    rw [show dir (D i) (fun x => c * f x) = fun x => c * dir (D i) f x by
      funext x; simp [dir,fderiv_const_mul (d.differentiable (by simp) x)]]
    exact ih (h.2 i) (dir_inf d _)

theorem Ctrl.comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type}
    {D' : κ → F} (L : F →L[ℝ] E) (h : Ctrl D A n f) (d : ContDiff ℝ ∞ f)
    (t : ∀ i, ∃ j c, |c| ≤ (1:ℝ) ∧ L (D' i) = c • D j) :
    Ctrl D' A n (fun x => f (L x)) := by
  induction n generalizing f with
  | zero => exact fun x => h _
  | succ n ih =>
    refine ⟨ih h.1 d,fun i => ?_⟩
    obtain ⟨j,c,b,e⟩ := t i
    rw [show dir (D' i) (fun x => f (L x)) = fun x => c * dir (D j) f (L x) by
      funext x
      rw [dir_comp _ _ L (fun _ => L.hasFDerivAt) (d.differentiable (by simp)),e,
        dir,dir,map_smul,smul_eq_mul]]
    exact (ih (h.2 j) (dir_inf d _)).scale ((dir_inf d _).comp L.contDiff) b

theorem Ctrl.slot {p : Velocity → ℝ} (h : Ctrl basis A n p)
    (d : ContDiff ℝ ∞ p) (i : Fin 2) :
    Ctrl unit A n (fun x : Plane => p (x i)) := by
  refine Ctrl.comp (ContinuousLinearMap.proj i : Plane →L[ℝ] Velocity) h d (fun j => ?_)
  by_cases e : i = j.1
  · exact ⟨j.2,1,by simp,by simp [unit,e]⟩
  exact ⟨j.2,0,by simp,by simp [unit,Pi.single_eq_of_ne e]⟩

theorem Ctrl.of_flat {p : Velocity → ℝ} (h : Flat 1 A n p) : Ctrl basis A n p := by
  induction n generalizing p with
  | zero => exact fun x => by simpa using h x
  | succ n ih =>
    refine ⟨ih h.1,fun i => ih ?_⟩
    have v : partialS 1 i p = dir (basis i) p := funext fun x => one_mul _
    rw [← v]
    exact h.2 i

theorem ctrl_bump (K : ℝ) (n : ℕ) :
    ∃ C > 0, Ctrl basis C n (ballTest K) := by
  suffices ∀ g : Velocity → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∃ C > 0, Ctrl basis C n g from this _ (ballTest K).contDiff (ballTest K).hasCompactSupport
  induction n with
  | zero =>
    intro g d k
    obtain ⟨B,h⟩ := k.exists_bound_of_continuous d.continuous
    exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun x => (h x).trans (le_max_right _ _)⟩
  | succ n ih =>
    intro g d k
    obtain ⟨B,b,h⟩ := ih _ d k
    have t (i : Axis) := ih _ (dir_inf d (basis i))
      ((k.fderiv ℝ).comp_left (g := fun L : Velocity →L[ℝ] ℝ => L (basis i)) (by simp))
    choose C c u using t
    obtain ⟨M,w⟩ := (Set.finite_range C).bddAbove
    exact ⟨max B M,b.trans_le (le_max_left _ _),h.mono (le_max_left _ _), fun i =>
      (u i).mono ((w (mem_range_self i)).trans (le_max_right _ _))⟩

theorem mask_smooth (K ε : ℝ) : ContDiff ℝ ∞ (mask K ε) :=
  (contDiff_const.sub (ballTest K).contDiff).mul
    ((ballTest 2).contDiff.comp (ε^2 • ContinuousLinearMap.id ℝ Velocity).contDiff)

theorem mask_ctrl (K : ℝ) : ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, Ctrl basis C 3 (mask K ε) := by
  obtain ⟨A,a,h⟩ := ctrl_bump K 3
  obtain ⟨B,b,k⟩ := ctrl_bump 2 3
  refine ⟨2^3*(1+A)*B,by positivity,fun ε e => ?_⟩
  have u : Ctrl basis (1+A) 3 (fun y => 1 - ballTest K y) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      (Ctrl.const 1 (le_of_eq (abs_one (α := ℝ)))).add
        (h.scale (ballTest K).contDiff (c := -1) (by norm_num))
        contDiff_const (contDiff_const.mul (ballTest K).contDiff)
  refine Ctrl.mul (contDiff_const.sub (ballTest K).contDiff)
    ((ballTest 2).contDiff.comp (ε^2 • ContinuousLinearMap.id ℝ Velocity).contDiff) (by positivity) b.le u ?_
  exact Ctrl.comp (ε^2 • ContinuousLinearMap.id ℝ Velocity) k (ballTest 2).contDiff
    (fun i => ⟨i,ε^2,by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ e.1.le e.2,rfl⟩)

end KacLandau.Appendix.Printed
end
