import KacLandau.Difference

/-!
# L¹ consistency of the angular approximation

The rule for smooth observables below is used twice. Both compact tests of
the master equation and time slices of the tensor density are in its domain.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace KacLandau

variable {n : ℕ} (γ : ℝ) (l : Label n) (φ : Config n → ℝ) (x : Config n)

def rel (l : Label n) (x : Config n) := x l.1 - x l.2.1

def orbit (l : Label n) (φ : Config n → ℝ) (x : Config n) (s : ℝ) := φ (hit l s x)

def angular (l : Label n) (φ : Config n → ℝ) (x : Config n) := deriv (deriv (orbit l φ x)) 0

/-- Backward generator in angular coordinates. Both pairs of indices are
ordered. Each angular derivative has a factor 1/2 because the relative
velocity changes by two times the increment of the first particle. -/
def master (γ : ℝ) (n : ℕ) : Generator (Config n) :=
  fun φ x => ∑ l, ‖rel l x‖ ^ γ * angular l φ x / n

def discrete (m : ℕ) (l : Label n) (φ : Config n → ℝ) (x : Config n) :=
  freq γ m (rel l x) * centered (orbit l φ x) (radius m) / n

theorem discrete_eq (m : ℕ) :
    ((schedule n).step m)⁻¹ * (edge γ m l).delta φ x = discrete γ m l φ x := by
  have h := (radius_pos m).ne'
  have b := (reserve_pos n).ne'
  have e : (1:ℝ) ≤ n := by exact_mod_cast l.1.pos
  have a := zero_lt_one.trans_le e
  simp only [discrete,Jump.delta,edge,weight,centered,orbit,rel,hit,schedule,
    max_eq_right e,collide_zero]
  field_simp

def scaled (m : ℕ) (φ : Config n → ℝ) :=
  ((schedule n).step m)⁻¹ • ((batch γ m n).apply φ - φ)

theorem scaled_apply (m : ℕ) : scaled γ m φ x = ∑ l, discrete γ m l φ x := by
  simp only [scaled,Pi.smul_apply,Pi.sub_apply,Mix.apply,smul_eq_mul,add_sub_cancel_left,mul_sum]
  exact sum_congr rfl fun l _ => discrete_eq γ l φ x m

structure Twice (g p q : ℝ → ℝ) : Prop where
  first : ∀ s, HasDerivAt g (p s) s
  second : ∀ s, HasDerivAt p (q s) s
  cont : ContinuousAt q 0

theorem Twice.eq {g p q : ℝ → ℝ} (d : Twice g p q) : deriv (deriv g) 0 = q 0 := by
  rw [show deriv g = p from funext fun s => (d.first s).deriv,(d.second 0).deriv]

def AngularBound (γ : ℝ) (l : Label n) (φ : Config n → ℝ) (B : Config n → ℝ) : Prop :=
  ∀ x, ∃ p q, Twice (orbit l φ x) p q ∧ ∀ s, ‖rel l x‖ ^ γ * |q s| ≤ B x

structure Domain (γ : ℝ) (φ : Config n → ℝ) : Prop where
  int : Integrable φ
  bound : ∀ l : Label n, ∃ B, Integrable B ∧ AngularBound γ l φ B

variable {γ l φ} {B : Config n → ℝ}

theorem AngularBound.limit (h : AngularBound γ l φ B) (x) :
    Tendsto (fun m => discrete γ m l φ x) atTop (𝓝 (‖rel l x‖ ^ γ * angular l φ x / n)) := by
  obtain ⟨p,q,d,_⟩ := h x
  rw [angular,d.eq]
  exact ((freq_limit γ _).mul (centered_lim d.first d.second d.cont)).div_const _

theorem AngularBound.le (h : AngularBound γ l φ B) (x) (m) :
    |discrete γ m l φ x| ≤ B x / n := by
  obtain ⟨p,q,d,e⟩ := h x
  obtain ⟨s,_,hs⟩ := centered_exists d.first d.second (radius_pos m)
  rw [discrete,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_mul,
    abs_of_nonneg (freq_nn _ _ _),hs]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (e s))
    (Nat.cast_nonneg _)

theorem Domain.valid (h : Domain γ φ) : (collisions γ n).Valid φ (master γ n φ) := by
  choose B i b using h.bound
  let H := fun x => ∑ l, B l x / n
  have hi : Integrable H := integrable_finsetSum _ fun l _ => (i l).div_const _
  have a (x) : Tendsto (fun m => scaled γ m φ x) atTop (𝓝 (master γ n φ x)) := by
    simp_rw [scaled_apply,master]
    exact tendsto_finsetSum _ fun l _ => (b l).limit x
  have k (m x) : |scaled γ m φ x| ≤ H x := by
    rw [scaled_apply]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (b l).le x m)
  have y (x) : |master γ n φ x| ≤ H x := le_of_tendsto' (a x).abs fun m => k m x
  have u (m) : Integrable (scaled γ m φ) :=
    (((batch γ m n).int h.int).sub h.int).smul _
  have j : Integrable (master γ n φ) := hi.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun m => (u m).1) (ae_of_all _ a))
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (y x))
  refine Mix.valid (schedule n) (fun m => batch γ m n) h.int j ?_
  change Tendsto (fun m => ∫ x, |scaled γ m φ x - master γ n φ x|) atTop (𝓝 0)
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => ((u m).sub' j).abs.1) (hi.add hi) ?_ ?_
  · refine fun m => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (k m x) (y x))
  · exact ae_of_all _ fun x => by simpa using ((a x).sub_const (master γ n φ x)).abs

end KacLandau
end
