import KacLandau.HierarchySums

/-! # The terms where just one derivative hits the test

Regularize the logarithmic derivative in the first velocity. The
same weighted Fisher dissipation as in Proposition 2.2 controls every
component of the diffusion matrix times this derivative. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Rows
variable {T γ M L : ℝ} {f : Curve} {a : ScalarField} {P : PDF Velocity}
    {R : ℕ} {i j : Fin R}

def crossCost (b : Offset) (γ : ℝ) (P : PDF Velocity) (k l : Axis) (z : Velocity × Velocity) :=
  P z.1 * P z.2 * (diffusion γ (z.1-z.2) k l * b.p P k z.1)^2

theorem cross_nn (b : Offset) (γ : ℝ) (P : PDF Velocity) (k l : Axis) (z : Velocity × Velocity) :
    0 ≤ crossCost b γ P k l z :=
  mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (sq_nonneg _)

theorem cross_slice (s : Slice γ M L P) (d : Profile P.val) (b : Offset) (k l : Axis) :
    Integrable (crossCost b γ P k l) ∧
      (∫ z, crossCost b γ P k l z) ≤ (4 * powerConst M L) * b.amount γ P := by
  obtain ⟨i,h⟩ := s.bulk_int b d
  have m : Measurable (crossCost b γ P k l) := by
    have y := (b.p_rap k d).cont.measurable
    unfold crossCost
    fun_prop
  have e (z : Velocity × Velocity) : crossCost b γ P k l z ≤ 4 * bulk γ P (b.diss P) z := by
    have c := pairPower_nn γ (z.1-z.2)
    have p : b.p P k z.1 ^ 2 ≤ b.rate P z.1 :=
      (b.p_le P z.1 k).trans (le_add_of_nonneg_left (add_nonneg (matSq_nn _) (sq_nonneg _)))
    have g := mul_le_mul (diffusion_sq γ (z.1-z.2) k l) p (sq_nonneg _) (by positivity)
    unfold crossCost bulk
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg (P.nonneg z.1) (P.nonneg z.2)),
      mul_le_mul_of_nonneg_right (b.rate_diss P z.1) (mul_nonneg (P.nonneg z.2) c)]
  have t := (i.const_mul 4).mono_nonneg m.aestronglyMeasurable (ae_of_all _ (cross_nn _ _ _ _ _))
    (ae_of_all _ e)
  refine ⟨t,(integral_mono t (i.const_mul 4) e).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

def cross (γ : ℝ) (P : PDF Velocity) (k l : Axis) (z : Velocity × Velocity) :=
  diffusion γ (z.1-z.2) k l * (dx k P.val z.1 / P z.1)

theorem cross_square (h : Horizon γ T M L f a) (p : 0 < T) (info : FiniteFisher γ (f 0))
    (d : i ≠ j) (k l : Axis) :
    Square f T (fun t x => cross γ (f t) k l (x i,x j)) := by
  have r := h.ref.toRegular
  have m : Joint (fun t => cross γ (f t) k l) := by
    have y := joint_pdf r
    have v := joint_of_cont (H := fun t => dx k (f t).val) (r.time_dx k).time
      (fun _ ht => ((r.time_dx k).at_time ht).cont.measurable)
    unfold Joint at *
    exact (diffusion_meas γ k l |>.comp ((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd))).mul
      ((v.div y).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  refine pull_pair d m ?_
  obtain ⟨E,_,bnd⟩ := h.full p info
  let b : ℕ → Offset := fun n => ⟨shrink n,shrink_pos n⟩
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let X (n : ℕ) (z : ℝ × (Velocity × Velocity)) := crossCost (b n) γ (f z.1) k l z.2
  have y (n) : Integrable (X n) (μ.prod volume) ∧
      (∫ z, X n z ∂μ.prod volume) ≤ (4 * powerConst M L) * E := by
    have c : AEStronglyMeasurable (X n) (μ.prod volume) := by
      refine positive_meas (u := fun t => crossCost (b n) γ (f t) k l) ?_ ?_ T volume
      · intro t ht z
        exact ((r.rap.time _ ht _).mul (r.rap.time _ ht _)).mul
          ((continuousAt_const.mul ((r.time_p (b n) k).time t ht z.1)).pow 2)
      intro t ht
      have v := ((r.time_p (b n) k).at_time ht).cont.measurable
      unfold crossCost
      fun_prop
    have g := prod_bound c (fun _ => cross_nn _ _ _ _ _ _)
      ((bnd (b n)).1.const_mul (4 * powerConst M L)) ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht => cross_slice (h.slice ⟨ht.1.le,ht.2⟩) (r.profile ht.1) (b n) k l)
    refine ⟨g.1,g.2.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (bnd _).2
      (mul_nonneg (by norm_num) (zero_le_one.trans (powerConst_ge h.one h.mom.one)))
  refine (integral_limit_bound (u := X) (ae_of_all _ fun z => ?_) (fun n => (y n).1)
    (fun n => ae_of_all _ fun _ => cross_nn _ _ _ _ _ _) (fun n => (y n).2)).1
  by_cases z' : f z.1 z.2.1 = 0
  · simp only [X,crossCost,z',zero_mul]
    exact tendsto_const_nhds
  exact (((Offset.p_lim (u := b) shrink_lim z.2.1 k z').const_mul
    (diffusion γ (z.2.1-z.2.2) k l)).pow 2).const_mul _

end KacLandau.Hierarchy.Rows
end
