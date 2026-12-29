import KacLandau.Collision
import KacLandau.Mix

/-!
# The conservative collision scheme

At mesh index m the angle is h = 1/(m+1). We truncate the singular frequency
at 1/h. The time step is proportional to h³, with an explicit normalization
depending on the number of possible collisions.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

namespace KacLandau

abbrev Label (n : ℕ) := Fin n × Fin n × Axis × Axis

def radius (m : ℕ) := 1 / ((m:ℝ)+1)

theorem radius_pos (m) : 0 < radius m := by unfold radius; positivity

theorem radius_lim : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def reserve (n : ℕ) : ℝ := 1 / (2 * (Fintype.card (Label n) + 1 : ℝ))

theorem reserve_pos (n) : 0 < reserve n := by unfold reserve; positivity
theorem reserve_one (n) : reserve n ≤ 1 := by
  rw [reserve,div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Label n))]

def schedule (n : ℕ) : Grid where
  step m := reserve n * max 1 (n:ℝ) * radius m ^ 3
  pos m := mul_pos (mul_pos (reserve_pos n) (lt_max_of_lt_left one_pos))
    (pow_pos (radius_pos m) _)
  small := by simpa using (radius_lim.pow 3).const_mul (reserve n * max 1 (n:ℝ))

def freq (γ : ℝ) (m : ℕ) (z : Velocity) := min ((m:ℝ)+1) (‖z‖ ^ γ)

variable {n : ℕ} (γ : ℝ) (m : ℕ) (l : Label n)

theorem freq_nn (z) : 0 ≤ freq γ m z := by unfold freq; positivity

theorem freq_le (z) : radius m * freq γ m z ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (radius_pos m).le).trans_eq ?_
  exact div_mul_cancel₀ _ (by positivity)

theorem freq_limit (z : Velocity) :
    Tendsto (fun m => freq γ m z) atTop (𝓝 (‖z‖ ^ γ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (‖z‖ ^ γ))] with k hk
  exact (min_eq_right (by linarith : ‖z‖ ^ γ ≤ (k:ℝ)+1)).symm

def weight (x : Config n) := reserve n *
  (radius m * freq γ m (x l.1 - x l.2.1))

theorem weight_le (x : Config n) : weight γ m l x ≤ reserve n :=
  mul_le_of_le_one_right (reserve_pos _).le (freq_le _ _ _)

theorem weight_nn (x : Config n) : 0 ≤ weight γ m l x :=
  mul_nonneg (reserve_pos _).le (mul_nonneg (radius_pos _).le (freq_nn _ _ _))

def hit (l : Label n) (t : ℝ) := collide l.1 l.2.1 l.2.2.1 l.2.2.2 t

def edge : Jump (Config n) where
  go := hit l (radius m)
  back := hit l (-radius m)
  mp := collide_mp _ _ _ _ _
  invmp := collide_mp _ _ _ _ _
  left := collide_inv _ _ _ _ _
  right x := by
    simpa only [neg_neg,hit] using collide_inv l.1 l.2.1 l.2.2.1 l.2.2.2 (-radius m) x
  rate := weight γ m l
  meas := by unfold weight freq; fun_prop
  bound x := ⟨weight_nn _ _ _ _,(weight_le _ _ _ _).trans (reserve_one _)⟩
  same x := by simp only [hit,weight,freq,relative,norm_turn]

def batch (n : ℕ) : Mix (Label n) (Config n) where
  edges := edge γ m
  bound x := by
    change 2 * ∑ i, weight γ m i x ≤ 1
    have a := sum_le_card_nsmul univ (fun i => weight γ m i x) (reserve n)
      (fun i _ => weight_le _ _ _ _)
    rw [card_univ,nsmul_eq_mul,reserve,← mul_div_assoc,mul_one] at a
    refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc,div_le_one (by positivity)]
    linarith

def collisions (γ : ℝ) (n : ℕ) : Scheme (Config n) :=
  Mix.scheme (schedule n) (fun m => batch γ m n)

theorem collision_reversible (n : ℕ) : (collisions γ n).Reversible :=
  Mix.reversible _ _

theorem collision_conservative (n : ℕ) : (collisions γ n).Conservative := by
  intro w hw m
  exact (batch γ m n).fixed w
    (fun _ _ => hw _ _ (collide_energy _ _ _ _ _ _))
    (fun _ _ => hw _ _ (collide_energy _ _ _ _ _ _))

theorem collision_equivariant (n : ℕ) : (collisions γ n).Equivariant := by
  intro σ m w
  apply Test.ext
  intro x
  change (batch γ m n).apply (w.comp (reindex_meas σ)).val x =
    (batch γ m n).apply w.val (reindex σ x)
  unfold Mix.apply
  refine congrArg (_ + ·) ?_
  symm
  apply Fintype.sum_equiv (σ.prodCongr (σ.prodCongr (Equiv.refl _)))
  intro k
  simp only [batch,edge,Jump.delta,weight,hit,reindex_collide,Test.comp_apply]
  rfl

end KacLandau
end
