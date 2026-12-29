import KacLandau.SquareRate
import KacLandau.Window

/-! # Energy and tests for upgrading a weak initial trace -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.TraceEnergy

def density (γ : ℝ) (P : PDF Velocity) (v : Velocity) :=
  br γ v * vecSq (grad P.val v) + momentDensity γ P v

def D (γ : ℝ) (P : PDF Velocity) := ∫ v, density γ P v

def R (P : PDF Velocity) := ∫ v, P v * P v

def probe (P : PDF Velocity) (v : Velocity) := br (-4) v * P v

def J (P Q : PDF Velocity) := ∫ v, probe Q v ∂P.prob

def loss (γ M N : ℝ) := coercivity γ M + 2 * ((54 * budget M N ^ 2 * M) / (coercivity γ M / 2))

def gain (M N : ℝ) := 9 * (18 * budget M N ^ 2 * M) * (32 * M)

variable {γ M N : ℝ} {P Q : PDF Velocity}

theorem density_nn (γ : ℝ) (P : PDF Velocity) (v) : 0 ≤ density γ P v :=
  add_nonneg (mul_nonneg (br_pos _ _).le (vecSq_nn _)) (momentDensity_nn _ _ _)

theorem density_int (γ : ℝ) (p : Profile P.val) : Integrable (density γ P) :=
  (((br_growth γ).mul_rapid (rapid_sum univ (fun i _ => (p.rap_dx i).sq))).add
    (p.rap.mul_growth (br_growth (momentOrder γ)))).integrable

theorem D_nn (γ : ℝ) (P) : 0 ≤ D γ P := integral_nonneg (density_nn γ P)

theorem R_nn (P) : 0 ≤ R P := integral_nonneg fun _ => mul_self_nonneg _

theorem R_le (m : ∀ᵐ v, P v ≤ M) : R P ≤ M := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_self_nonneg _)
    (P.int.mul_const M) ?_).trans_eq ?_
  · filter_upwards [m] with v h
    exact mul_le_mul_of_nonneg_left h (P.nonneg _)
  rw [integral_mul_const,P.mass,one_mul]

theorem loss_nn (γ : ℝ) (m : 1 ≤ M) (N : ℝ) : 0 ≤ loss γ M N := by
  have k := coercivity_pos γ m
  have u := zero_le_one.trans m
  unfold loss
  positivity

theorem gain_nn (m : 1 ≤ M) (N : ℝ) : 0 ≤ gain M N := by
  have u := zero_le_one.trans m
  unfold gain
  positivity

theorem R_point (s : Slice γ M N P) (d : Spatial γ P.val) (e : NormalEnergy P)
    (v : Velocity) (u : P v ≤ M) :
    2 * -dot (grad P.val v) (flux γ P.val v) + coercivity γ M * density γ P v ≤
      loss γ M N * momentDensity γ P v := by
  let p : Velocity → Vec := fun _ _ => 0
  have a : residual P P p v = grad P.val v := by
    funext i
    simp [residual,p,grad,dx]
  have b : infoDensity γ P p v = 0 := by simp [infoDensity,p,vecSq]
  have k := elliptic v d e s.one s.cap (grad P.val v)
  have h := sq_young' (half_pos (coercivity_pos γ s.one))
    (mul_nonneg (br_pos γ v).le (vecSq_nn (grad P.val v)))
    (add_nonneg (infoDensity_nn γ P p v) (momentDensity_nn γ P v))
    (mul_nonneg (by positivity) (zero_le_one.trans s.one))
    (s.force_dot d.toProfile p v u u _)
  have t := flux_decomp γ P P p v
  rw [a] at t
  rw [b,zero_add] at h
  rw [t]
  unfold loss density
  linarith only [h,k]

theorem R_rate (s : Slice γ M N P) (d : Spatial γ P.val) (e : NormalEnergy P)
    {a : Velocity → ℝ} (j : Rapid a) (h : ∀ v, a v = landau γ P.val v) :
    2 * (∫ v, P v * a v) + coercivity γ M * D γ P ≤ loss γ M N * N := by
  have u : (∫ v, P v * a v) = ∫ v, -dot (grad P.val v) (flux γ P.val v) := by
    have z : (fun v => -dot (grad P.val v) (flux γ P.val v)) =
        fun v => P v * a v - (P v * landau γ P.val v +
          ∑ i, dx i P.val v * flux γ P.val v i) := by
      funext v
      simp only [h,sub_add_cancel_left,dot,grad,dx]
    rw [z,integral_sub (j.right_int P.int) d.flux_ibp.int,d.flux_ibp.zero,sub_zero]
  have v : Integrable (fun x => -dot (grad P.val x) (flux γ P.val x)) :=
    (integrable_finsetSum univ fun i _ =>
      (d.flux_rapid i).right_int (d.rap_dx i).integrable).neg
  have g : Integrable (momentDensity γ P) := P.expect_int.mp s.int
  rw [u,D,← integral_const_mul,← integral_const_mul,← integral_add (v.const_mul _)
    ((density_int γ d.toProfile).const_mul _)]
  refine (integral_mono_ae ((v.const_mul _).fun_add ((density_int γ d.toProfile).const_mul _))
    (g.const_mul (loss γ M N)) (s.cap.mono fun x hx => R_point s d e x hx)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (loss_nn _ s.one _)
  simpa only [P.expect,momentDensity] using s.bound

end KacLandau.TraceEnergy
end
