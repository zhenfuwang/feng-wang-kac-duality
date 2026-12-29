import KacLandau.EntropyRootDirection

/-!
# The exact angular square-root energy

The score space includes inactive labels such as a particle paired with
itself. Compact tests cannot see the score on a collision diagonal.
Orthogonal truncation there preserves all score equations. For a
minimum-norm score this removes no energy.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} (v : ScoreSpace g) (l : Label n)

def active (v : ScoreSpace g) (l : Label n) (x : Config n) :=
  if ‖rel l x‖ = 0 then 0 else v.ofLp l x

theorem active_le (x : Config n) : ‖active v l x‖ ≤ ‖v.ofLp l x‖ := by
  unfold active
  split <;> simp

theorem active_mem : MemLp (active v l) 2 g.prob :=
  (Lp.memLp (v.ofLp l)).mono
    ((Measurable.ite (measurableSet_eq_fun (rel_cont l).norm.measurable measurable_const)
      measurable_const (Lp.stronglyMeasurable (v.ofLp l)).measurable).aestronglyMeasurable)
    (ae_of_all _ (active_le v l))

def project (v : ScoreSpace g) : ScoreSpace g :=
  WithLp.toLp 2 fun l => (active_mem v l).toLp _

theorem project_score (w : WeakScore γ g v) : WeakScore γ g (project v) := by
  intro k u
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (w k u)
  refine integral_congr_ae ((active_mem v j).coeFn_toLp.mono fun x h => ?_)
  change (active_mem v j).toLp _ x * u.test γ j x = _
  rw [h,active]
  split
  · rename_i h
    have a : x ∉ tsupport (u.val j) := fun a =>
      (radius_pos k).not_ge ((u.away j x a).trans_eq h)
    simp [Field.test,image_eq_zero_of_notMem_tsupport a]
  rfl

theorem project_le : ‖project v‖^2 ≤ ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(active_mem v j).coeFn_toLp] with x hx
  exact (congrArg norm hx).le.trans (active_le v j x)

theorem energy_identity (γ : ℝ) (x : Config n) :
    4 * (fullRate γ l x * (direction γ g v l x)^2) = g x * (active v l x)^2 := by
  have z : fullRate γ l x = weight γ l x ^ 2 := (sq_sqrt (full_nn _ _ _)).symm
  by_cases h : ‖rel l x‖ = 0
  · simp [direction,inverse,active,h]
  rw [z,direction,inverse,active,ite_eq_right h,ite_eq_right h,mul_pow,div_pow,mul_pow,
    sq_sqrt (g.nonneg x)]
  have t := weight_pos γ l h
  field_simp
  ring

theorem energy_int (γ : ℝ) :
    Integrable (fun x => fullRate γ l x * (direction γ g v l x)^2) := by
  refine ((g.expect_int.mp (active_mem v l).integrable_sq).div_const 4).congr
    (ae_of_all _ fun x => ?_)
  exact (div_eq_iff (by norm_num : (4:ℝ) ≠ 0)).mpr
    ((energy_identity v l γ x).symm.trans (mul_comm _ _))

def production (γ : ℝ) (D : Label n → Config n → ℝ) :=
  4 * ∑ j, ∫ x, fullRate γ j x * (D j x)^2

theorem project_eq (γ : ℝ) : production γ (direction γ g v) = ‖project v‖^2 := by
  rw [production,Finset.mul_sum,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  simp only [energy_identity]
  rw [← g.expect,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ((active_mem v j).coeFn_toLp.mono fun x hx => ?_)
  change active v j x ^ 2 = ⟪(active_mem v j).toLp _ x,(active_mem v j).toLp _ x⟫
  rw [hx,Real.inner_apply,sq]

theorem minimal_eq (w : WeakScore γ g v)
    (a : ∀ u, WeakScore γ g u → ‖v‖^2 ≤ ‖u‖^2) :
    production γ (direction γ g v) = ‖v‖^2 :=
  (project_eq v γ).trans (le_antisymm (project_le v) (a _ (project_score v w)))

end KacLandau.Barrier.Entropy.Root
end
