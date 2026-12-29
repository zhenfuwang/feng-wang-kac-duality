import KacLandau.TraceEnergy

/-!
# A bilinear estimate for the weak equation

In the time variable s we freeze the test at time t. The decaying weight
absorbs the difference between the powers in the upper and lower ellipticity
bounds for the Landau matrix.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.TraceEnergy

variable {γ M N : ℝ} {P Q : PDF Velocity}

theorem one_br {p : ℝ} (h : 0 ≤ p) (v : Velocity) : 1 ≤ br p v :=
  (br_zero v).symm.le.trans (br_mono h _)

theorem A_grad (s : Slice γ M N P) (d : Profile P.val) (v : Velocity) (i j : Axis) :
    (aBar γ P.val v i j * dx j P.val v) ^ 2 ≤
      budget M N ^ 2 * M * br (γ+4) v * (br γ v * vecSq (grad P.val v)) := by
  have a := sq_of_abs (s.A_le d v i j)
  rw [mul_pow,br_sq] at a
  have g : aBar γ P.val v i j ^ 2 ≤ budget M N ^ 2 * M * (br (γ+4) v * br γ v) := by
    rw [br_mul,show γ+4+γ = 2*(γ+2) by ring]
    exact a.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) s.one) (br_pos _ _).le)
  rw [mul_pow]
  exact (mul_le_mul g (vecSq_le (grad P.val v) j) (sq_nonneg _)
    ((sq_nonneg _).trans g)).trans_eq (by ring)

theorem flux_sq (s : Slice γ M N P) (d : Profile P.val) (v : Velocity)
    (u : P v ≤ M) (i : Axis) :
    flux γ P.val v i ^ 2 ≤ 18 * budget M N ^ 2 * M * br (γ+4) v * density γ P v := by
  have k := sq_sum3_le (u := fun j => aBar γ P.val v i j * dx j P.val v)
    (A_grad s d v i)
  have h := (s.force_B d v i u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (br_mono (show γ ≤ γ + 4 by linarith) v)
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans s.one))) (momentDensity_nn _ _ _))
  unfold flux density
  refine (sq_diff _ _).trans ?_
  linarith only [k,h,sq_nonneg (bBar γ P.val v i * P v)]

theorem probe_diff (p : Profile Q.val) : Differentiable ℝ (probe Q) :=
  (br_diff _).mul p.diff

theorem probe_rapid (p : Profile Q.val) : Rapid (probe Q) :=
  (br_growth _).mul_rapid p.rap

theorem probe_dx (p : Profile Q.val) (i : Axis) (v : Velocity) :
    dx i (probe Q) v = br (-4) v * (dx i Q.val v - (4 * Q v * tilt i v)) := by
  unfold probe
  rw [dx_mul _ _ (br_diff _) p.diff,dx_br']
  ring

theorem probe_dx_rapid (p : Profile Q.val) (i : Axis) : Rapid (dx i (probe Q)) := by
  rw [show dx i (probe Q) = _ from funext (probe_dx p i)]
  have b : Growth (tilt i) := Growth.of_bound (tilt_diff i).continuous
    (C := 1) (fun x => by rw [Real.norm_eq_abs]; exact tilt_le _ _)
  exact (br_growth _).mul_rapid ((p.rap_dx i).sub
    (((growth_const _).mul_rapid p.rap).mul_growth b))

theorem probe_sq (s : Slice γ M N Q) (p : Profile Q.val) (v : Velocity) (u : Q v ≤ M)
    (i : Axis) :
    br (γ+4) v * dx i (probe Q) v ^ 2 ≤ 32 * M * density γ Q v := by
  have b : (4 * Q v * tilt i v)^2 ≤ 16 * (M * Q v) := by
    rw [mul_pow,mul_pow]
    refine (mul_le_of_le_one_right (by positivity) (show tilt i v ^ 2 ≤ 1 by
      simpa using sq_of_abs (tilt_le i v))).trans ?_
    rw [show (4:ℝ)^2 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left ((sq _).le.trans
      (mul_le_mul_of_nonneg_right u (Q.nonneg _))) (by norm_num)
  have m := (sq_diff (dx i Q.val v) (4 * Q v * tilt i v)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (vecSq_le (grad Q.val v) i) b) (by norm_num))
  have a : br (γ-4) v * vecSq (grad Q.val v) ≤
      M * (br γ v * vecSq (grad Q.val v)) :=
    (mul_le_mul_of_nonneg_right (br_mono (by linarith : γ-4 ≤ γ) _) (vecSq_nn _)).trans
      (le_mul_of_one_le_left (mul_nonneg (br_pos _ _).le (vecSq_nn _)) s.one)
  have k : br (γ-4) v * Q v ≤ momentDensity γ Q v := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (br_mono (by linarith [s.hi,momentOrder_ge γ]) v)
      (Q.nonneg _)
  rw [probe_dx p,mul_pow,br_sq,← mul_assoc,br_mul,
    show γ+4+2*(-4) = γ-4 by ring]
  refine (mul_le_mul_of_nonneg_left m (br_pos _ _).le).trans ?_
  unfold density
  linarith only [a,mul_nonneg (br_pos (γ-4) v).le (vecSq_nn (grad Q.val v)),
    mul_le_mul_of_nonneg_left k (zero_le_one.trans s.one)]

theorem cross_sq (s : Slice γ M N P) (d : Profile P.val) (l : Slice γ M N Q)
    (p : Profile Q.val) (v : Velocity) (u : P v ≤ M) (w : Q v ≤ M) :
    (∑ i, flux γ P.val v i * dx i (probe Q) v)^2 ≤
      gain M N * density γ P v * density γ Q v := by
  rw [gain,mul_assoc (9:ℝ),mul_assoc (9:ℝ),mul_assoc (9:ℝ)]
  apply sq_sum3_le
  intro i
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_right (flux_sq s d v u i) (sq_nonneg (dx i (probe Q) v))
  have g := mul_le_mul_of_nonneg_left (probe_sq l p v w i)
    (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 18 * budget M N ^ 2)
      (zero_le_one.trans s.one)) (density_nn γ P v))
  linarith only [h,g]

theorem J_rate (s : Slice γ M N P) (d : Spatial γ P.val) (l : Slice γ M N Q)
    (p : Profile Q.val) {a : Velocity → ℝ} (j : Rapid a)
    (h : ∀ v, a v = landau γ P.val v) {η : ℝ} (e : 0 < η) :
    (∫ v, a v * probe Q v) ≤ η * D γ P + gain M N / η * D γ Q := by
  let r := fun v => ∑ i, flux γ P.val v i * dx i (probe Q) v
  have k := short_ibp (F := fun i v => flux γ P.val v i) d.flux_short (probe_diff p)
    (probe_rapid p).growth (fun i => (probe_dx_rapid p i).growth)
  have b : Integrable r := integrable_finsetSum univ fun i _ =>
    ((d.flux_rapid i).mul (probe_dx_rapid p i)).integrable
  have z := k.zero
  change (∫ v, r v + landau γ P.val v * probe Q v) = 0 at z
  simp_rw [← h] at z
  rw [integral_add b (j.mul (probe_rapid p)).integrable] at z
  rw [eq_neg_of_add_eq_zero_right z,← integral_neg,D,D,← integral_const_mul,
    ← integral_const_mul,← integral_add ((density_int _ d.toProfile).const_mul _)
      ((density_int _ p).const_mul _)]
  refine integral_mono_ae b.neg (((density_int _ d.toProfile).const_mul _).fun_add
    ((density_int _ p).const_mul _)) ?_
  filter_upwards [s.cap,l.cap] with v hv hq
  exact sq_young' e (density_nn _ _ _) (density_nn _ _ _) (gain_nn s.one _)
    (cross_sq s d.toProfile l p v hv hq)

end KacLandau.TraceEnergy
end
