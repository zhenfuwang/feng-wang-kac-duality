import KacLandau.Rotation
import KacLandau.SystemLimit

/-!
# A single binary collision

Keep the center of mass fixed and rotate the relative velocity. The map
on the entire configuration space is a volume-preserving linear equivalence.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology RealInnerProductSpace ENNReal

namespace KacLandau
variable {n : ℕ} (i j : Fin n) (a b : Axis) (t : ℝ) (x : Config n) (z : Velocity)

def kick (i j : Fin n) : Velocity →L[ℝ] Config n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => Pi.single i z - Pi.single j z
    map_add' := fun x y => by
      funext k
      simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply]
      split_ifs <;> abel
    map_smul' := fun r x => by
      funext k
      simp only [Pi.sub_apply,Pi.single_apply,Pi.smul_apply,RingHom.id_apply]
      split_ifs <;> simp }

theorem kick_apply (k : Fin n) :
    kick i j z k = (if k = i then z else 0) - (if k = j then z else 0) := by
  change (Pi.single i z : Config n) k - (Pi.single j z : Config n) k = _
  simp [Pi.single_apply]

@[simp] theorem kick_diag : kick i i z = 0 := by ext; simp [kick_apply]

theorem kick_left (h : i ≠ j) : kick i j z i = z := by simp [kick_apply,h]
theorem kick_right (h : i ≠ j) : kick i j z j = -z := by simp [kick_apply,Ne.symm h]

theorem kick_norm : ‖kick i j z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
  rw [kick_apply]
  split_ifs <;> simp

theorem kick_energy (h : i ≠ j) :
    energy (x + kick i j z) = energy x + 2 * ⟪x i - x j,z⟫ + 2 * ‖z‖ ^ 2 := by
  have aux (k : Fin n) : kinetic ((x + kick i j z) k) =
      kinetic (x k) + (if k = i then 2 * ⟪x k,z⟫ + ‖z‖ ^ 2 else 0) +
      (if k = j then -2 * ⟪x k,z⟫ + ‖z‖ ^ 2 else 0) := by
    by_cases e : k = i
    · subst k
      simp only [Pi.add_apply,kick_left _ _ _ h,kinetic,norm_add_sq_real]
      simp [h]; ring
    by_cases d : k = j
    · subst k
      simp [kick_right _ _ _ h,kinetic,norm_add_sq_real,e]; ring
    simp [kick_apply,e,d]
  unfold energy total
  simp only [aux,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,inner_sub_left]
  ring

def push (a b : Axis) (t : ℝ) (z : Velocity) :=
  (1/2:ℝ) • (turn a b t z - z)

def collide (i j : Fin n) (a b : Axis) (t : ℝ) (x : Config n) :=
  x + kick i j (push a b t (x i - x j))

@[simp] theorem collide_zero : collide i j a b 0 x = x := by simp [collide,push]

theorem collide_apply (k : Fin n) :
    collide i j a b t x k = x k + kick i j (push a b t (x i - x j)) k := rfl

@[simp] theorem relative :
    collide i j a b t x i - collide i j a b t x j = turn a b t (x i - x j) := by
  by_cases h : i = j
  · simp [h]
  rw [collide_apply,collide_apply,kick_left _ _ _ h,kick_right _ _ _ h]
  unfold push
  module

theorem collide_inv : collide i j a b (-t) (collide i j a b t x) = x := by
  rw [collide,relative,push,turn_inv,collide,push,← neg_sub (turn a b t (x i - x j)) (x i - x j),
    smul_neg,map_neg,add_neg_cancel_right]

theorem push_kinetic :
    2 * ⟪z,push a b t z⟫ + 2 * ‖push a b t z‖ ^ 2 = 0 := by
  unfold push
  rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),mul_pow,norm_sub_sq_real,
    norm_turn,real_inner_comm z]
  ring

@[simp] theorem collide_energy : energy (collide i j a b t x) = energy x := by
  by_cases h : i = j
  · simp [h,collide]
  rw [collide,kick_energy _ _ _ _ h,add_assoc,push_kinetic,add_zero]

def collisionEquiv : Config n ≃ₗ[ℝ] Config n where
  toFun := collide i j a b t
  invFun := collide i j a b (-t)
  left_inv := collide_inv i j a b t
  right_inv y := by simpa using collide_inv i j a b (-t) y
  map_add' v w := by
    simp only [collide,push,Pi.add_apply,
      show v i + w i - (v j + w j) = (v i-v j) + (w i-w j) by abel,turn_add]
    rw [show ∀ r s u v : Velocity, r + s - (u + v) = r - u + (s - v) from
      fun _ _ _ _ => by abel,smul_add,map_add]
    abel
  map_smul' r v := by
    simp only [collide,push,Pi.smul_apply,← smul_sub,turn_smul,RingHom.id_apply]
    rw [smul_comm (1/2:ℝ),map_smul,smul_add]

@[fun_prop] theorem continuous_collide : Continuous (collide i j a b t) :=
  (collisionEquiv i j a b t).toContinuousLinearEquiv.continuous

@[fun_prop] theorem measurable_collide : Measurable (collide i j a b t) :=
  (continuous_collide i j a b t).measurable

theorem shell_pos (n : ℕ) : 0 < volume (shell n 1) := by
  apply volume.measure_pos_of_mem_nhds (x := (0 : Config n))
  have h : energy (0 : Config n) < 1 := by simp [energy,total,kinetic]
  exact (energy_cont.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hx => hx.le

/-- The change-of-variables constant is pinned down by the invariant energy
ball, whose measure is positive and finite. -/
theorem collide_mp : MeasurePreserving (collide i j a b t) := by
  let e := collisionEquiv i j a b t
  let c := ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹|
  have d : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  have p : Measure.map (collide i j a b t) volume = c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume d
  have m := measurable_collide i j a b t
  have h := congrArg (fun μ : Measure (Config n) => μ (shell n 1)) p
  have pre : collide i j a b t ⁻¹' shell n 1 = shell n 1 := by ext; simp [shell]
  change volume.map _ (shell n 1) = (c • volume) (shell n 1) at h
  rw [Measure.map_apply m (shell_compact _ _).measurableSet,pre,Measure.smul_apply,smul_eq_mul] at h
  have e' : c = 1 := (ENNReal.mul_left_inj (shell_pos n).ne'
    (shell_compact n 1).measure_lt_top.ne).mp (h.symm.trans (one_mul _).symm)
  exact ⟨m,by rw [p,e',one_smul]⟩

theorem reindex_collide (σ : Perm n) :
    collide i j a b t (reindex σ x) = reindex σ (collide (σ i) (σ j) a b t x) := by
  funext k
  simp [reindex,collide,kick_apply,σ.injective.eq_iff]

end KacLandau
end
