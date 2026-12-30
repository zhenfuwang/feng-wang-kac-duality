import KacLandau.ViscosityCompact

/-!
# Positive viscosity by symmetric rotations and translations

At fixed viscosity, interleave angular jumps with Cartesian nearest-neighbour
jumps. The rates give a positive self-adjoint Markov step. The angular rate is
constant along each orbit even when the radial cutoff is only measurable.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk

/-- A uniform bound suffices for the fixed-viscosity walk. The time step
is divided by the bound so the angular jump probabilities stay positive.
A unit cutoff gives exactly the previous time step. -/
structure Profile (χ : ℝ → ℝ) where
  height : ℝ
  ge : 1 ≤ height
  meas : Measurable χ
  range : ∀ t, χ t ∈ Set.Icc 0 height

instance {χ : ℝ → ℝ} : Coe (Truncation χ) (Profile χ) where
  coe c := ⟨1,le_rfl,c.meas,c.unit⟩

variable {n : ℕ} {ε : ℝ} {χ : ℝ → ℝ} (γ : ℝ) (p : 0 < ε) (cut : Profile χ)

abbrev Directions (n : ℕ) := Label n ⊕ (Fin n × Axis)

def budget (n : ℕ) : ℝ := 1 / (2 * (Fintype.card (Directions n) + 1 : ℝ))

theorem pos (n : ℕ) : 0 < budget n := by unfold budget; positivity

theorem le_one (n : ℕ) : budget n ≤ 1 := by
  rw [budget,div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Directions n))]

def portion (ε : ℝ) (n : ℕ) := budget n / (1 + |ε|)

theorem portion_pos (ε : ℝ) (n : ℕ) : 0 < portion ε n := by
  have := pos n
  unfold portion
  positivity

theorem portion_le (ε : ℝ) (n : ℕ) : portion ε n ≤ budget n :=
  div_le_self (pos n).le (le_add_of_nonneg_right (abs_nonneg _))

theorem Profile.pos : 0 < cut.height := one_pos.trans_le cut.ge

def grid (ε : ℝ) (cut : Profile χ) (n : ℕ) : Grid where
  step m := portion ε n / cut.height * radius m ^ 3
  pos m := mul_pos (div_pos (portion_pos ε n) cut.pos) (pow_pos (radius_pos m) _)
  small := by simpa using (radius_lim.pow 3).const_mul (portion ε n / cut.height)

def rate (γ ε : ℝ) (cut : Profile χ) (m : ℕ) (l : Label n) (x : Config n) :=
  portion ε n / cut.height * (radius m * freq γ m (rel l x)) * χ (‖rel l x‖ / ε) / n

variable (m : ℕ)

theorem rate_bound (l : Label n) (x : Config n) :
    rate γ ε cut m l x ∈ Set.Icc 0 (budget n) := by
  have e : 1 ≤ (n:ℝ) := by exact_mod_cast l.1.pos
  have f := mul_nonneg (radius_pos m).le (freq_nn γ m (rel l x))
  have h := mul_nonneg (div_pos (portion_pos ε n) cut.pos).le f
  have a := cut.range (‖rel l x‖ / ε)
  exact ⟨div_nonneg (mul_nonneg h a.1) (Nat.cast_nonneg _),
    (div_le_self (mul_nonneg h a.1) e).trans ((mul_le_mul
      (mul_le_of_le_one_right (div_pos (portion_pos ε n) cut.pos).le (freq_le _ _ _))
      a.2 a.1 (div_pos (portion_pos ε n) cut.pos).le).trans
      ((div_mul_cancel₀ _ cut.pos.ne').le.trans (portion_le ε n)))⟩

def rotation (ε : ℝ) (l : Label n) : Jump (Config n) where
  go := hit l (radius m)
  back := hit l (-radius m)
  mp := collide_mp _ _ _ _ _
  invmp := collide_mp _ _ _ _ _
  left := collide_inv _ _ _ _ _
  right x := by
    simpa only [neg_neg,hit] using collide_inv l.1 l.2.1 l.2.2.1 l.2.2.2 (-radius m) x
  rate := rate γ ε cut m l
  meas := by have b := cut.meas; unfold rate freq rel; fun_prop
  bound x := ⟨(rate_bound γ cut m l x (ε := ε)).1,
    (rate_bound γ cut m l x (ε := ε)).2.trans (le_one _)⟩
  same x := by simp only [hit,rate,freq,rel,relative,norm_turn]

include p in
theorem heat_le (n : ℕ) : portion ε n / cut.height * (radius m * ε) ≤ budget n := by
  refine (mul_le_mul_of_nonneg_right (div_le_self (portion_pos ε n).le cut.ge)
    (mul_nonneg (radius_pos m).le p.le)).trans ?_
  rw [portion,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (pos n).le
  exact (mul_le_of_le_one_left p.le (radius_sizes.range m).2).trans
    ((le_abs_self ε).trans (le_add_of_nonneg_left zero_le_one))

def axis (i : Fin n × Axis) : Config n := Pi.single i.1 (basis i.2)

def thermal (i : Fin n × Axis) : Jump (Config n) where
  go x := x + radius m • axis i
  back x := x + (-radius m) • axis i
  mp := measurePreserving_add_right volume _
  invmp := measurePreserving_add_right volume _
  left x := by simp
  right x := by simp
  rate _ := portion ε n / cut.height * (radius m * ε)
  meas := measurable_const
  bound _ := ⟨mul_nonneg (div_pos (portion_pos ε n) cut.pos).le (mul_nonneg (radius_pos m).le p.le),
    (heat_le p cut m n).trans (le_one _)⟩
  same _ := rfl

def choices (n : ℕ) : Mix (Directions n) (Config n) where
  edges := Sum.elim (rotation γ cut m ε) (thermal p cut m)
  bound x := by
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ (budget n) ?_)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    swap
    · rw [card_univ,nsmul_eq_mul,budget,← mul_div_assoc,mul_one,
        ← mul_div_assoc,div_le_one (by positivity)]
      linarith
    · rintro (l|i) _
      · exact (rate_bound γ cut m l x (ε := ε)).2
      · exact heat_le p cut m n

def walk_profile (n : ℕ) : Scheme (Config n) :=
  Mix.scheme (grid ε cut n) (fun j => choices γ p cut j n)

theorem reversible_profile (n : ℕ) : (walk_profile γ p cut n).Reversible := Mix.reversible _ _

abbrev walk (t : Truncation χ) (n : ℕ) := walk_profile γ p (t : Profile χ) n

theorem reversible (t : Truncation χ) (n : ℕ) : (walk γ p t n).Reversible :=
  reversible_profile γ p (t : Profile χ) n

end KacLandau.Barrier.ViscousWalk
end
