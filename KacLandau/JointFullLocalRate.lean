import KacLandau.JointFullRates

/-! # The pair estimate for smooth radial rates under any invariant cutoff -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}

variable {γ ε : ℝ} {χ : ℝ → ℝ}
open Barrier


def lossAt (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Fin n) (f : Config n → ℝ) (x : Config n) :=
  f x * ∑ k : Axis, localLoss (rateAt γ ε χ i j) (i,j,axis k) (potential f) x

theorem rate_bound (s : Frequency γ ε χ n) (r : i ≠ j) {x : Config n}
    (e : z i j x ≠ 0) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) :
    rateAt γ ε χ i j x / ‖z i j x‖ ^ 2 * balance (-3) i j f x ≤
      lossAt γ ε χ i j f x := by
  obtain ⟨u,a,b,k⟩ := s.slope i j x e
  have m (l : Axis) := local_slot _ (one (s.smooth i j)) x u r e (s.nn _ _ _) k
    (one (Y_two i j l (log_diff d p)))
  have t := mul_le_mul_of_nonneg_left (sum_le_sum (s := Finset.univ) fun l _ => m l) (p x).le
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at t
  have y : rateAt γ ε χ i j x / ‖z i j x‖ ^ 2 * balance u i j f x ≤ lossAt γ ε χ i j f x := by
    refine le_trans (le_of_eq ?_) t
    unfold balance K J; ring
  refine le_trans ?_ y
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (s.nn _ _ _) (sq_nonneg _))
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (by nlinarith)
    (mul_nonneg (p x).le (sum_nonneg fun _ _ => sq_nonneg _))

theorem Weight.product (h : Weight i j w) (v : Weight i j g) :
    Weight i j (fun x => w x * g x) :=
  ⟨h.smooth.mul v.smooth,h.compact.mul_right,fun _ => mul_nonneg (h.nn _) (v.nn _),
    fun a b t x => by rw [h.invariant,v.invariant]⟩

theorem Weight.rate (h : Weight i j w) (s : Frequency γ ε χ n) :
    Weight i j (fun x => w x * rateAt γ ε χ i j x) :=
  ⟨h.smooth.mul (one (s.smooth i j)),h.compact.mul_right,
    fun _ => mul_nonneg (h.nn _) (s.nn _ _ _),
    fun a b t x => by rw [h.invariant,Full.invariant]⟩

theorem rate_nonneg (s : Frequency γ ε χ n) (h : Weight i j w)
    (e : EvenPair i j f) (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) :
    0 ≤ Q w (lossAt γ ε χ i j f) := by
  by_cases r : i = j
  · subst j
    have m (k : Axis) : tangent (i,i,axis k) (potential f) = fun _ => 0 := by
      funext y; simp [tangent,firstV]
    simp [Q,lossAt,localLoss,form,dir,m]
  let l : Label n := (i,j,0,0)
  have y := Root.Uniqueness.separate n
  let D := lossAt γ ε χ i j f
  have c : Continuous D := d.continuous.mul (continuous_finsetSum _
    (fun _ _ => local_cont _ (one (s.smooth i j)) _ ((log_diff d p).of_le (by decide))))
  have v (k) := ((h.product (W_weight 0 i j k)).rate s)
  have t := tendsto_integral_of_dominated_convergence (fun x => ‖w x * D x‖)
    (fun k => (((Root.loc_smooth k l).continuous.mul (h.smooth.continuous.mul c))).aestronglyMeasurable)
    (h.int c).norm (fun k => ae_of_all _ fun x => by
      rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (Root.unit k l x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Root.unit k l x).2)
    (show ∀ᵐ x, Tendsto (fun k => Root.localize k l x * (w x * D x)) atTop
      (𝓝 (w x * D x)) from y.mono (fun x hx => by
        simpa using (Root.loc_lim l (hx l r).ne').mul_const (w x * D x)))
  refine ge_of_tendsto t (.of_forall fun k => ?_)
  refine (angular_nonneg (γ := -3) le_rfl (by norm_num) (v k) r e d p).trans (integral_mono_ae
    ((v k).int (balance_cont _ i j d p)) (((Root.loc_smooth k l).continuous.mul
      (h.smooth.continuous.mul c)).integrable_of_hasCompactSupport (Root.loc_compact k l).mul_right) ?_)
  filter_upwards [y] with x hx
  change w x * W 0 i j k x * rateAt γ ε χ i j x * _ ≤ Root.localize k l x * (w x * D x)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rate_bound s r (norm_pos_iff.mp (hx l r)) d p)
      (h.nn _)) (Root.unit k l x).1)
  simp only [W,power,Real.rpow_zero,l]; ring

end KacLandau.JointFisher.Angular.Full
end
