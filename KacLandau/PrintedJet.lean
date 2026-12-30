import KacLandau.PrintedPacket

/-! # Weighted Cartesian derivative bounds for the core score -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

variable {ρ ε A B : ℝ} {f g w p q : Velocity → ℝ}

def partialS (ρ : ℝ) (i : Axis) (f : Velocity → ℝ) (x : Velocity) := ρ * dx i f x

theorem partialS_smooth (d : ContDiff ℝ ∞ f) (ρ : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (partialS ρ i f) :=
  contDiff_const.mul ((d.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

def Jet (ρ : ℝ) (w : Velocity → ℝ) (A : ℝ) : ℕ → (Velocity → ℝ) → Prop :=
  Nat.rec (motive := fun _ => (Velocity → ℝ) → Prop)
    (fun f => ∀ x, |f x| ≤ A * w x)
    (fun _ prev f => prev f ∧ ∀ i, prev (partialS ρ i f))

abbrev Flat (ρ A : ℝ) := Jet ρ (fun _ => 1) A

variable {n : ℕ}

theorem Jet.mono (h : Jet ρ w A n f) (e : A ≤ B) (r : ∀ x, 0 ≤ w x) :
    Jet ρ w B n f := by
  induction n generalizing f with
  | zero => exact fun x => (h x).trans (mul_le_mul_of_nonneg_right e (r x))
  | succ n ih => exact ⟨ih h.1,fun i => ih (h.2 i)⟩

theorem flat_sub (d : ContDiff ℝ ∞ f) (e : ContDiff ℝ ∞ g)
    (h : Flat ρ A n f) (k : Flat ρ B n g) : Flat ρ (A+B) n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (h x) (k x))
  | succ n ih =>
    refine ⟨ih d e h.1 k.1,fun i => ?_⟩
    rw [show partialS ρ i (fun x => f x - g x) =
      fun x => partialS ρ i f x - partialS ρ i g x from funext fun x => by
        simp only [partialS,dx_sub i x (d.differentiable (by simp)) (e.differentiable (by simp)),mul_sub]]
    exact ih (partialS_smooth d _ _) (partialS_smooth e _ _) (h.2 i) (k.2 i)

theorem flat_mul (d : ContDiff ℝ ∞ f) (e : ContDiff ℝ ∞ g) (a : 0 ≤ A) (b : 0 ≤ B)
    (h : Flat ρ A n f) (k : Flat ρ B n g) : Flat ρ (2^n*A*B) n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    rw [abs_mul,pow_zero,one_mul,mul_one]
    exact mul_le_mul (by simpa using h x) (by simpa using k x) (abs_nonneg _) a
  | succ n ih =>
    refine ⟨Jet.mono (ih d e h.1 k.1) (by rw [pow_succ]; nlinarith [show 0 ≤ 2^n*A*B by positivity])
      (fun _ => zero_le_one), fun i => ?_⟩
    have u := partialS_smooth d ρ i
    have v := partialS_smooth e ρ i
    have hn : Flat ρ A n (fun x => -partialS ρ i f x) := by
      suffices ∀ {m : ℕ} {l : Velocity → ℝ}, ContDiff ℝ ∞ l → Flat ρ A m l →
          Flat ρ A m (fun x => -l x) from this u (h.2 i)
      intro m
      induction m with
      | zero => exact fun {_} _ t x => by rw [abs_neg]; exact t x
      | succ m im =>
        intro l dl t
        refine ⟨im dl t.1,fun j => ?_⟩
        rw [show partialS ρ j (fun x => -l x) = fun x => -partialS ρ j l x by
          funext x; simp [partialS,dx,dir,fderiv_fun_neg]]
        exact im (partialS_smooth dl _ _) (t.2 j)
    rw [show partialS ρ i (fun x => f x * g x) =
      fun x => f x * partialS ρ i g x - (-partialS ρ i f x) * g x from funext fun x => by
        simp only [partialS,dx_mul i x (d.differentiable (by simp)) (e.differentiable (by simp))]
        ring, show 2^(n+1)*A*B = 2^n*A*B + 2^n*A*B by ring]
    exact flat_sub (d.mul v) (u.neg.mul e) (ih d v h.1 (k.2 i)) (ih u.neg e hn k.1)

def quotientCap (A : ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) A (fun n x => x + 2^n * x * x)

theorem quotientCap_step (A : ℝ) (n : ℕ) :
    quotientCap A (n+1) = quotientCap A n + 2^n * quotientCap A n * quotientCap A n := rfl

theorem quotientCap_pos (a : 0 < A) (n : ℕ) : 0 < quotientCap A n := by
  induction n with
  | zero => exact a
  | succ n ih => rw [quotientCap_step]; positivity

theorem flat_div (d : ContDiff ℝ ∞ f) (e : ContDiff ℝ ∞ w) (a : 0 < A)
    (p : ∀ x, 0 < w x) (h : Jet ρ w A n f) (k : Jet ρ w A n w) :
    Flat ρ (quotientCap A n) n (fun x => f x / w x) := by
  have nz := fun x => (p x).ne'
  induction n generalizing f with
  | zero =>
    intro x
    rw [abs_div,abs_of_pos (p x),mul_one]
    exact (div_le_iff₀ (p x)).mpr (h x)
  | succ n ih =>
    have t := ih d h.1 k.1
    have y := quotientCap_pos a n
    rw [quotientCap_step]
    refine ⟨Jet.mono t (le_add_of_nonneg_right (by positivity)) (fun _ => zero_le_one),fun i => ?_⟩
    have u := partialS_smooth d ρ i
    have v := partialS_smooth e ρ i
    rw [show partialS ρ i (fun x => f x / w x) =
      fun x => partialS ρ i f x / w x - f x / w x * (partialS ρ i w x / w x) by
        funext x
        simp only [partialS,dx_div i x (d.differentiable (by simp)) (e.differentiable (by simp)) nz]
        ring]
    exact flat_sub (u.div e nz) ((d.div e nz).mul (v.div e nz)) (ih u (h.2 i) k.1)
      (flat_mul (d.div e nz) (v.div e nz) y.le y.le t (ih v (k.2 i) k.1))

theorem Jet.val (h : Jet ρ w A n f) (x : Velocity) : |f x| ≤ A * w x := by
  induction n with
  | zero => exact h x
  | succ n ih => exact ih h.1

theorem dx_smooth (d : ContDiff ℝ ∞ p) (i : Axis) : ContDiff ℝ ∞ (dx i p) :=
  (d.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Jet.up (l : ∀ x, |f x| ≤ A * w x) (r : ∀ i, Jet ρ w A n (partialS ρ i f)) :
    Jet ρ w A (n+1) f := by
  induction n with
  | zero => exact ⟨l,r⟩
  | succ n ih => exact ⟨ih (fun i => (r i).1),r⟩

theorem Packet.jet (h : Packet ρ ε A p q) (a : 1 ≤ A) (r : 0 < ρ) :
    Jet ρ (fun x => p x + ε^4) A 4 (fun x => p x + ε^4) := by
  have d := h.smooth
  refine Jet.up (fun x => ?_) (fun i => ?_)
  · rw [abs_of_nonneg (add_nonneg (h.pos _) (by positivity))]
    exact le_mul_of_one_le_left (add_nonneg (h.pos _) (by positivity)) a
  rw [show partialS ρ i (fun x => p x + ε^4) = fun x => ρ * dx i p x by
    funext x; rw [partialS,dx_add i x (d.differentiable (by simp)) (differentiable_const _),
      dx_const,add_zero]]
  refine Jet.up (fun x => ?_) (fun j => ?_)
  · rw [abs_mul,abs_of_pos r]
    exact h.d1 i x
  rw [show partialS ρ j (fun x => ρ * dx i p x) =
      fun x => ρ^2 * dx j (dx i p) x by
    funext x; rw [partialS,dx_const_mul _ _ _ ((dx_smooth d i).differentiable (by simp))]; ring]
  refine Jet.up (fun x => ?_) (fun k => ?_)
  · rw [abs_mul,abs_of_pos (pow_pos r 2)]
    exact h.d2 j i x
  rw [show partialS ρ k (fun x => ρ^2 * dx j (dx i p) x) =
      fun x => ρ^3 * dx k (dx j (dx i p)) x by
    funext x; rw [partialS,dx_const_mul _ _ _ ((dx_smooth (dx_smooth d i) j).differentiable (by simp))]; ring]
  refine Jet.up (fun x => ?_) (fun l => ?_)
  · rw [abs_mul,abs_of_pos (pow_pos r 3)]
    exact h.d3 k j i x
  rw [show partialS ρ l (fun x => ρ^3 * dx k (dx j (dx i p)) x) =
      fun x => ρ^4 * dx l (dx k (dx j (dx i p))) x by
    funext x; rw [partialS,dx_const_mul _ _ _ ((dx_smooth (dx_smooth (dx_smooth d i) j) k).differentiable (by simp))]; ring]
  intro x
  rw [abs_mul,abs_of_pos (pow_pos r 4)]
  exact h.d4 l k j i x

theorem flat_rescale (r : ρ ∈ Ioc (0:ℝ) 1) (a : 0 ≤ A)
    (h : Flat ρ A n f) {m : ℕ} {g : Velocity → ℝ} (e : f = fun x => ρ^m * g x)
    (dg : ContDiff ℝ ∞ g) : Flat 1 (A / ρ^(m+n)) n g := by
  have z := r.1
  induction n generalizing f m g with
  | zero =>
    intro x
    have u := h x
    rw [e,abs_mul,abs_of_pos (pow_pos z m),mul_one] at u
    rwa [mul_one,le_div_iff₀ (by positivity),mul_comm,add_zero]
  | succ n ih =>
    refine ⟨Jet.mono (ih h.1 e dg) (div_le_div_of_nonneg_left a (by positivity)
      (pow_le_pow_of_le_one z.le r.2 (by omega))) (fun _ => zero_le_one),fun i => ?_⟩
    rw [show m + (n+1) = m+1+n by omega]
    refine ih (h.2 i) ?_ (partialS_smooth dg 1 i)
    funext x
    rw [e,partialS,dx_const_mul _ _ _ (dg.differentiable (by simp)),partialS]
    ring

def score (p : Velocity → ℝ) (ε : ℝ) (i : Axis) (x : Velocity) := dx i p x / (p x + ε^4)

theorem Packet.score_smooth (h : Packet ρ ε A p q) (s : 0 < ε) (i : Axis) :
    ContDiff ℝ ∞ (score p ε i) :=
  (dx_smooth h.smooth i).div (h.smooth.add contDiff_const)
    (fun x => (add_pos_of_nonneg_of_pos (h.pos x) (pow_pos s 4)).ne')

theorem Packet.score_jet (h : Packet ρ ε A p q) (a : 1 ≤ A) (r : ρ ∈ Ioc (0:ℝ) 1)
    (s : 0 < ε) (i : Axis) : Flat 1 (quotientCap A 3 / ρ^4) 3 (score p ε i) := by
  have w := h.jet a r.1
  have b := zero_lt_one.trans_le a
  have d := h.smooth.add (contDiff_const (c := ε^4))
  have z (x : Velocity) : 0 < p x + ε^4 := add_pos_of_nonneg_of_pos (h.pos _) (by positivity)
  have v := partialS_smooth d ρ i
  refine flat_rescale (m := 1) r (quotientCap_pos b 3).le
    (flat_div v d b z (w.2 i) w.1) ?_ (h.score_smooth s i)
  funext x
  change partialS ρ i (fun x => p x + ε^4) x / _ = _
  rw [partialS,dx_add _ _ (h.smooth.differentiable (by simp)) (differentiable_const _),
    dx_const,score]
  ring

end KacLandau.Appendix.Printed
end
