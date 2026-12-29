import KacLandau.HierarchySpatialSample

/-! # Transposing a collision against a bounded measurable marginal

A symmetric difference of rotations is self-adjoint for volume. Passing
to the limit on the density side requires no derivative of the dual. -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy.SpatialRows
open Cluster Rows

variable {R N : ℕ} {e : Fin R → Fin N} {P : PDF Velocity} {G : Factors R}
  {H : Factors N} {W : Test (Config N)} {u S : Labels R} {i j p q : Fin R}
  {γ t : ℝ} {f : Curve} {a : ScalarField}

def stepAngle (γ : ℝ) (m : ℕ) (l : Label R) (v : Config R → ℝ) (x : Config R) :=
  freq γ m (rel l x) * centered (orbit l v x) (radius m)

theorem step_eq (m : ℕ) (l : Label R) (v : Config R → ℝ) (x : Config R) :
    stepAngle γ m l v x =
      (R : ℝ) * ((schedule R).step m)⁻¹ * (edge γ m l).delta v x := by
  have n : (R : ℝ) ≠ 0 := by exact_mod_cast l.1.pos.ne'
  rw [mul_assoc,discrete_eq,discrete,mul_div_cancel₀ _ n]
  rfl

theorem step_integrable (m : ℕ) (l : Label R) (F : PDF (Config R)) (v : Test (Config R)) :
    Integrable (stepAngle γ m l v.val) F.prob := by
  rw [PDF.expect_int]
  simp_rw [step_eq,mul_left_comm (F _) ((R : ℝ) * _)]
  exact ((edge γ m l).int_right F.int v).const_mul _

theorem step_limit (l : Label R) {F : PDF (Config R)} (d : Domain γ F.val)
    (v : Test (Config R)) :
    Tendsto (fun m => ∫ x, stepAngle γ m l v.val x ∂F.prob) atTop
      (𝓝 (pair (angularTerm γ l F.val) v)) := by
  have n : (R : ℝ) ≠ 0 := by exact_mod_cast l.1.pos.ne'
  obtain ⟨B,k,b⟩ := d.bound l
  have z (m) : (∫ x, stepAngle γ m l v.val x ∂F.prob) =
      ∫ x, stepAngle γ m l F.val x * v x := by
    rw [PDF.expect]
    simp only [step_eq,mul_assoc,mul_left_comm (F _) (R:ℝ),
      mul_left_comm (F _) (((schedule R).step m)⁻¹),integral_const_mul,Jump.rev _ F.int v]
  simp_rw [z]
  refine tendsto_integral_of_dominated_convergence B ?_ k ?_ ?_
  · intro m
    simp_rw [step_eq, mul_assoc]
    exact ((v.mul ((edge γ m l).int F.int)).const_mul _ |>.const_mul _).1
  · intro m
    refine ae_of_all _ fun x => ?_
    have r := (b.le x m)
    rw [discrete,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)] at r
    have q := (div_le_div_iff_of_pos_right (lt_of_le_of_ne (Nat.cast_nonneg (α := ℝ) R) n.symm)).mp r
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v.norm_le x)).trans q
  refine ae_of_all _ fun x => ?_
  have j := (b.limit x).const_mul (R:ℝ)
  simp only [discrete,mul_div_cancel₀ _ n] at j
  exact j.mul_const _

theorem angle_pair (i j : Fin R) (G : Factors R) (m : ∀ i, Profile (G i).val)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (v : Test (Config R)) :
    pair (edgeAction γ (product G).val i j) v =
      2 * ∑ c : Axis, ∑ d : Axis, pair (angularTerm γ (i,j,c,d) (product G).val) v := by
  have b := product_smooth G m
  have y := (product_domain _ m lo hi).angular_integrable b
  have e : edgeAction γ (product G).val i j = fun x => 2 * ∑ c : Axis, ∑ d : Axis,
      angularTerm γ (i,j,c,d) (product G).val x := by
    funext x
    have eq (c d : Axis) : angular (i,j,c,d) (product G).val x =
        jet (x i - x j) c d (relGrad i j (product G).val x) (relHess i j (product G).val x) := by
      rw [angular_eq _ _ _ b]
      exact jet_eval (kick i j) (fderiv ℝ (product G).val x)
        (fderiv ℝ (fderiv ℝ (product G).val) x) _ _ _
    simp only [angularTerm,eq,rel,jet_sum,edgeAction]
    ring
  rw [e]
  simp only [pair,mul_assoc,sum_mul,integral_const_mul]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => v.mul (y (i,j,c,d))]
  simp only [integral_finsetSum _ fun d _ => v.mul (y (i,j,_,d))]

theorem hit_draw (he : Function.Injective e) (hi : i ∈ u) (hj : j ∈ u)
    (c d : Axis) (s : ℝ) (x : Config R) (y : Config N) :
    hit (e i,e j,c,d) s (draw e u x y) = draw e u (hit (i,j,c,d) s x) y := by
  funext k
  change collide _ _ _ _ _ _ _ = _
  rw [collide_apply,drawn he hi,drawn he hj]
  by_cases hk : k ∈ u.image e
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    rw [drawn he hr,drawn he hr,hit,collide_apply]
    simp [kick_apply,he.eq_iff]
  have a : k ≠ e i := fun l => hk (l.symm ▸ mem_image_of_mem e hi)
  have b : k ≠ e j := fun l => hk (l.symm ▸ mem_image_of_mem e hj)
  simp [kick_apply,a,b,draw,splice,hk]

theorem step_draw (he : Function.Injective e) (hi : i ∈ u) (hj : j ∈ u)
    (c d : Axis) (m : ℕ) (x : Config R) :
    (∫ y, stepAngle γ m (e i,e j,c,d) W.val (draw e u x y) ∂law N P.prob) =
      stepAngle γ m (i,j,c,d) (view P W e u).val x := by
  have j' (s) : Integrable (fun y => W (draw e u (hit (i,j,c,d) s x) y)) (law N P.prob) :=
    (W.comp ((mp_splice P.prob (u.image e)).measurable.comp
      (measurable_const.prodMk measurable_id))).integrable _
  simp only [stepAngle,rel,drawn he hi,drawn he hj,centered,orbit,hit_draw he hi hj,
    integral_const_mul,integral_div]
  rw [integral_sub ((j' _).fun_add (j' _)) ((j' _).const_mul _),
    integral_add (j' _) (j' _), integral_const_mul]
  rfl

theorem edge_draw (he : Function.Injective e) (hi : i ∈ u) (hj : j ∈ u)
    (h : ∀ r ∈ u, H (e r) = G r)
    (m : ∀ r, Profile (G r).val) (b : ∀ r, Profile (mix H (u.image e) P r).val)
    (lo : -3 ≤ γ) (up : γ ≤ 1) :
    L γ H P W (u.image e) (e i) (e j) =
      pair (edgeAction γ (product G).val i j) (view P W e u) := by
  rw [L,angle_pair _ _ _ b lo up,angle_pair _ _ _ m lo up]
  refine congrArg (2 * ·) (sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
  refine tendsto_nhds_unique (step_limit _ (product_domain _ b lo up) W) ?_
  refine (step_limit _ (product_domain _ m lo up) (view P W e u)).congr fun r => ?_
  exact (transport he h (step_integrable r _ _ W) (fun _ _ => rfl)
    _ (step_draw he hi hj c d r)).symm

theorem edge_vanish (he : Function.Injective e) (hi : i ∉ u) (hj : j ∉ u)
    (m : ∀ r, Profile (G r).val) (lo : -3 ≤ γ) (up : γ ≤ 1) :
    pair (edgeAction γ (product G).val i j) (view P W e u) = 0 := by
  rw [angle_pair _ _ _ m lo up,← mul_zero (2:ℝ)]
  refine congrArg (2 * ·) (sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_)
  refine tendsto_nhds_unique (step_limit _ (product_domain _ m lo up) (view P W e u))
    (tendsto_const_nhds.congr fun r => ?_)
  have b (x : Config R) (s : ℝ) :
      orbit (i,j,c,d) (view P W e u).val x s = view P W e u x := by
    refine view_congr he fun k hk => ?_
    have a : k ≠ i := ne_of_mem_of_not_mem hk hi
    have z : k ≠ j := ne_of_mem_of_not_mem hk hj
    simp [hit,collide_apply,kick_apply,a,z]
  have a (x : Config R) : stepAngle γ r (i,j,c,d) (view P W e u).val x = 0 := by
    rw [stepAngle,centered,b,b,b,← two_mul,sub_self,zero_div,mul_zero]
  simp only [a,integral_zero]

end KacLandau.Hierarchy.SpatialRows
end
