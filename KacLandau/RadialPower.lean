import KacLandau.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Powers of the Japanese bracket and regularized interaction powers -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau

theorem hess_symm {f : Velocity → ℝ} (d : ContDiff ℝ 2 f) (x : Velocity) (i j : Axis) :
    hess f x i j = hess f x j i :=
  d.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem dx_swap {f : Velocity → ℝ} (d : ContDiff ℝ 2 f) (x : Velocity) (i j : Axis) :
    dx i (dx j f) x = dx j (dx i f) x := by
  rw [dx_dx _ _ _ d,dx_dx _ _ _ d,hess_symm d x i j]

/-- The power ⟨v⟩^p of the Japanese bracket. -/
def br (p : ℝ) (v : Velocity) := size v ^ (p/2)

theorem br_pos (p : ℝ) (v) : 0 < br p v := Real.rpow_pos_of_pos (size_pos _) _

@[fun_prop] theorem br_growth (p : ℝ) : Growth (br p) := growth_size_pow _

@[fun_prop] theorem br_cont (p : ℝ) : Continuous (br p) := (br_growth p).cont

@[fun_prop] theorem br_diff (p : ℝ) : Differentiable ℝ (br p) :=
  size_diff.rpow_const (fun x => Or.inl (size_pos x).ne')

@[simp] theorem br_zero (v) : br 0 v = 1 := by simp [br]

@[simp] theorem br_two (v) : br 2 v = size v := by norm_num [br]

@[simp] theorem br_origin (p : ℝ) : br p 0 = 1 := by simp [br,size,kinetic]

theorem br_mono {p q : ℝ} (h : p ≤ q) (v) : br p v ≤ br q v :=
  Real.rpow_le_rpow_of_exponent_le (size_ge _) (by linarith)

theorem br_ge {p : ℝ} (h : 0 ≤ p) (v) : 1 ≤ br p v := (br_zero v).symm.le.trans (br_mono h v)

theorem br_add (p q : ℝ) (v) : br (p+q) v = br p v * br q v := by
  rw [br,add_div,Real.rpow_add (size_pos _)]
  rfl

theorem br_sub (p q : ℝ) (v) : br (p-q) v = br p v / br q v := by
  rw [br,sub_div,Real.rpow_sub (size_pos _)]
  rfl

theorem br_neg (p : ℝ) (v) : br (-p) v = (br p v)⁻¹ := by
  simpa only [zero_sub,br_zero,one_div] using br_sub 0 p v

theorem br_sq (p : ℝ) (v) : br p v ^ 2 = br (2*p) v := by
  rw [two_mul,br_add,sq]

theorem norm_le_br (v : Velocity) : ‖v‖ ≤ br 1 v := by
  have h : ‖v‖^2 ≤ br 1 v ^ 2 := by
    rw [br_sq,mul_one,br_two]
    exact le_add_of_nonneg_left zero_le_one
  nlinarith [br_pos 1 v]

theorem br_sub_le {p : ℝ} (hp : 0 ≤ p) (v w : Velocity) :
    br p (v-w) ≤ 2 ^ (p/2) * br p v * br p w := by
  unfold br
  rw [← Real.mul_rpow (by norm_num) (size_pos v).le,
    ← Real.mul_rpow (mul_nonneg (by norm_num) (size_pos v).le) (size_pos w).le]
  exact Real.rpow_le_rpow (size_pos _).le (size_sub _ _) (by linarith)

theorem dx_br (p : ℝ) (i : Axis) (v : Velocity) :
    dx i (br p) v = p * br (p-2) v * v i := by
  unfold br
  rw [dx_rpow _ _ size_diff (size_pos _).ne',dx_size,show (p-2)/2 = p/2-1 by ring]
  ring

/-- Regularize the singularity by adding ε to the squared radius. -/
def pot (γ ε : ℝ) (z : Velocity) := (kinetic z + ε) ^ (γ/2)

variable {γ ε : ℝ}

theorem pot_zero (γ : ℝ) (z) : pot γ 0 z = ‖z‖ ^ γ := by
  rw [pot,add_zero,kinetic,← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),
    show 2*(γ/2) = γ by ring]

theorem pot_one (γ : ℝ) (z) : pot γ 1 z = br γ z := by rw [pot,add_comm]; rfl

theorem rad_pos (e : 0 < ε) (z) : 0 < kinetic z + ε := add_pos_of_nonneg_of_pos (kinetic_nn z) e

theorem pot_nn (γ : ℝ) (e : 0 ≤ ε) (z) : 0 ≤ pot γ ε z :=
  Real.rpow_nonneg (add_nonneg (kinetic_nn z) e) _

theorem pot_pos (γ : ℝ) (e : 0 < ε) (z) : 0 < pot γ ε z := Real.rpow_pos_of_pos (rad_pos e z) _

@[fun_prop] theorem pot_diff (γ : ℝ) (e : 0 < ε) : Differentiable ℝ (pot γ ε) :=
  (kinetic_diff.add (differentiable_const _)).rpow_const (fun z => Or.inl (rad_pos e z).ne')

theorem dx_pot (γ : ℝ) (e : 0 < ε) (i : Axis) (z : Velocity) :
    dx i (pot γ ε) z = γ * pot γ ε z / (kinetic z + ε) * z i := by
  unfold pot
  rw [dx_rpow _ _ (show Differentiable ℝ (fun v => kinetic v + ε) by fun_prop)
    (rad_pos e z).ne',Real.rpow_sub_one (rad_pos e z).ne',
    dx_add _ _ kinetic_diff (differentiable_const _),dx_kinetic,dx_const]
  ring

theorem pot_lim (γ : ℝ) (z : Velocity) (hz : z ≠ 0) :
    Tendsto (fun ε => pot γ ε z) (𝓝[>] 0) (𝓝 (‖z‖ ^ γ)) := by
  rw [← pot_zero]
  have a : kinetic z ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  exact ((continuousAt_const.add continuousAt_id).rpow_const
    (Or.inl (show kinetic z + (0:ℝ) ≠ 0 by simpa using a))).continuousWithinAt

theorem pot_nonpos (q : γ ≤ 0) (e : 0 ≤ ε) {z : Velocity} (h : z ≠ 0) :
    pot γ ε z ≤ ‖z‖ ^ γ := by
  rw [← pot_zero,pot,pot,add_zero]
  exact Real.rpow_le_rpow_of_nonpos (pow_pos (norm_pos_iff.mpr h) _)
    (le_add_of_nonneg_right e) (by linarith)

theorem pot_nonneg (p : 0 ≤ γ) (e : 0 ≤ ε) (a : ε ≤ 1) (z) :
    pot γ ε z ≤ br γ z := by
  rw [← pot_one,pot,pot]
  exact Real.rpow_le_rpow (add_nonneg (kinetic_nn _) e) (by linarith) (by linarith)

theorem pot_le (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 ≤ ε) (a : ε ≤ 1)
    {k : ℕ} (s : 1 ≤ k) (t : k ≤ 2) (z : Velocity) :
    pot γ ε z * ‖z‖ ^ k ≤ rough z := by
  rcases le_total γ 0 with q|q
  · by_cases h : z = 0
    · subst z
      simpa [zero_pow (show k ≠ 0 by omega)] using (rough_pos 0).le
    refine (mul_le_mul_of_nonneg_right (pot_nonpos q e h) (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [← Real.rpow_add_natCast (norm_ne_zero_iff.mpr h)]
    have sk : (1:ℝ) ≤ k := by exact_mod_cast s
    have tk : (k:ℝ) ≤ 2 := by exact_mod_cast t
    exact rough_power (by linarith) (by linarith) _
  · have c := (pot_nonneg q e a z).trans ((br_mono (show γ ≤ 2 by linarith) z).trans_eq (br_two _))
    refine (mul_le_mul c ((pow_le_pow_left₀ (norm_nonneg _) (norm_le_size z) k).trans
      (pow_le_pow_right₀ (size_ge z) t)) (pow_nonneg (norm_nonneg _) _) (size_pos _).le).trans ?_
    unfold rough
    exact le_add_of_le_of_nonneg (by ring_nf; exact le_rfl) (singular_nn _)

def strength (γ : ℝ) (k : ℕ) (z : Velocity) := ‖z‖ ^ γ * ‖z‖ ^ k

theorem strength_mild (l : -3 ≤ γ) (r : γ ≤ 1) {k : ℕ} (s : 1 ≤ k) (t : k ≤ 2) :
    Mild (strength γ k) := by
  refine ⟨by unfold strength; fun_prop,1,zero_le_one,fun z => ?_⟩
  rw [strength,abs_of_nonneg (by positivity),one_mul,← pot_zero]
  exact pot_le l r le_rfl zero_le_one s t _

end KacLandau
end
