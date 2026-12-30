import KacLandau.JointFullPair

/-! # Removal of radial cutoffs from the pair estimate -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


open Barrier

def W (γ : ℝ) (i j : Fin n) (k : ℕ) (x : Config n) :=
  Root.localize k (i,j,0,0) x * (power i j γ x / ‖z i j x‖ ^ 2)

theorem W_weight (γ : ℝ) (i j : Fin n) (k : ℕ) : Weight i j (W γ i j k) := by
  let l : Label n := (i,j,0,0)
  refine ⟨?_,(Root.loc_compact k l).mul_right,?_,?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases h : ‖rel l x‖ = 0
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(rel_cont l).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖rel l x‖ < radius k by rw [h]; exact radius_pos k))] with y hy
      unfold W
      rw [Root.small k l hy.le,zero_mul]
    have a : ContDiff ℝ 1 (rel l) := (L i j).contDiff
    exact (Root.loc_smooth k l).contDiffAt.mul
      (((a.contDiffAt.norm ℝ (norm_ne_zero_iff.mp h)).rpow_const_of_ne h).div
       (a.norm_sq ℝ).contDiffAt (pow_ne_zero 2 h))
  · intro x
    exact mul_nonneg (Root.unit k l x).1
      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
  intro a b s x
  change Root.localize k (i,j,a,b) (hit (i,j,a,b) s x) *
    (‖rel (i,j,a,b) (hit (i,j,a,b) s x)‖ ^ γ / ‖rel (i,j,a,b) (hit (i,j,a,b) s x)‖ ^ 2) = _
  rw [Root.loc_hit,norm_rel_hit]
  rfl

theorem pair_zero (γ : ℝ) (i : Fin n) (f : Config n → ℝ) :
    pairLoss γ i i f = fun _ => 0 := by
  funext x
  have m (k : Axis) : tangent (i,i,axis k) (potential f) = fun _ => 0 := by
    funext y; simp [tangent,firstV]
  simp [pairLoss,loss,form,dir,m]

theorem pair_nonneg {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1) (e : EvenPair i j f)
    (d : ContDiff ℝ 3 f) (p : ∀ x, 0 < f x) (u : Weight i j w) (b : Integrable (fun x => w x * pairLoss γ i j f x)) :
    0 ≤ Q w (pairLoss γ i j f) := by
  by_cases r : i = j
  · subst j; simp [pair_zero,Q]
  let l : Label n := (i,j,0,0)
  have y := Root.Uniqueness.separate n
  have j' (k : ℕ) : Integrable (fun x => Root.localize k l x * (w x * pairLoss γ i j f x)) :=
    b.bdd_mul (Root.loc_smooth k l).continuous.aestronglyMeasurable (c := 1) (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (Root.unit k l x).1).le.trans (Root.unit k l x).2)
  have t := tendsto_integral_of_dominated_convergence (fun x => ‖w x * pairLoss γ i j f x‖)
    (fun k => (j' k).1) b.norm (fun k => ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_of_nonneg (Root.unit k l x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (Root.unit k l x).2)
    (show ∀ᵐ x, Tendsto (fun k => Root.localize k l x * (w x * pairLoss γ i j f x)) atTop
      (𝓝 (w x * pairLoss γ i j f x)) from y.mono (fun x hx => by
        simpa using (Root.loc_lim l (hx l r).ne').mul_const (w x * pairLoss γ i j f x)))
  refine ge_of_tendsto t (.of_forall fun k => ?_)
  have a := W_weight γ i j k
  have h : Weight i j (fun x => W γ i j k x * w x) :=
    ⟨a.smooth.mul u.smooth, a.compact.mul_right,fun x => mul_nonneg (a.nn x) (u.nn x),
      fun b c s x => by rw [a.invariant,u.invariant]⟩
  refine (angular_nonneg lo hi h r e d p).trans (integral_mono_ae
    (h.int (balance_cont γ i j d p)) (j' k) ?_)
  filter_upwards [y] with x hx
  rw [W,mul_assoc,mul_assoc,mul_left_comm _ (w x)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bound γ r (norm_pos_iff.mp (hx l r)) d p) (u.nn x)) (Root.unit k l x).1

end KacLandau.JointFisher.Angular.Full
end
