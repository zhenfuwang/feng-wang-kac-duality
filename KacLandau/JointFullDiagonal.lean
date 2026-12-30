import KacLandau.JointFullCut

/-! # Vanishing of the first angular jet on the collision diagonal -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


theorem even_kick (r : i ≠ j) (d : ContDiff ℝ 1 f) (e : EvenPair i j f)
    {x : Config n} (o : z i j x = 0) (u : Velocity) :
    fderiv ℝ f x (kick i j u) = 0 := by
  let S : Config n →L[ℝ] Config n :=
    ContinuousLinearMap.id ℝ _ - (kick i j).comp (L i j)
  have m (y) : S y = swap i j y := rfl
  have q : S (kick i j u) = -kick i j u := by
    rw [m,swap,z_kick r,two_smul,map_add]; abel
  have t : S x = x := by simp [m,swap,o]
  have a := ((d.differentiable one_ne_zero (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv
  rw [show f ∘ S = f from funext e,t] at a
  have v := congrArg (fun l : Config n →L[ℝ] ℝ => l (kick i j u)) a
  simp only [ContinuousLinearMap.comp_apply,q,map_neg] at v
  linarith

theorem angular_diag (r : i ≠ j) (d : ContDiff ℝ 2 f) (e : EvenPair i j f)
    (a b : Axis) (u : Config n) {x : Config n} (o : z i j x = 0) :
    dir u (X i j a b f) x = 0 := by
  rw [X,commute _ d.contDiffAt,B_apply]
  have m : firstV (i,j,a,b) x = 0 := by
    simp [firstV,rel,show x i - x j = 0 from o]
  rw [tangent,m,map_zero,zero_add]
  exact even_kick r (one d) e o _

/-- Multiplying by an invariant weight is unnecessary in this local estimate. -/
theorem diag_bound (r : i ≠ j) (d : ContDiff ℝ 1 f) (k : HasCompactSupport f)
    (v : ∀ x, z i j x = 0 → f x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C / scale x ^ order n * ‖z i j x‖ := by
  let G (x : Config n) := f x * scale x ^ order n
  have b : ContDiff ℝ 1 G := d.mul ((contDiff_const.add (energy_smooth.of_le (by decide))).pow _)
  obtain ⟨C,j'⟩ := Root.Uniqueness.lip b k.mul_right
  refine ⟨C,by positivity,fun x => ?_⟩
  let y := x - kick i j ((1/2:ℝ) • z i j x)
  have e : z i j y = 0 := by
    unfold y
    rw [← L_apply,map_sub,L_apply,L_apply,z_kick r]
    module
  have m : G y = 0 := by unfold G; rw [v _ e,zero_mul]
  have l := j'.dist_le_mul x y
  rw [Real.dist_eq,m,sub_zero,dist_eq_norm,sub_sub_cancel] at l
  unfold G at l
  rw [abs_mul,
    abs_of_pos (pow_pos (scale_pos x) _)] at l
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (scale_pos x) _)]
  exact l.trans (mul_le_mul_of_nonneg_left ((kick_norm _ _ _).trans (half_norm _)) (by positivity))

end KacLandau.JointFisher.Angular.Full
end
