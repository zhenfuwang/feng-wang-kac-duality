import KacLandau.FisherTime

/-! # Approximation of C¹ tests by compactly supported tests -/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ContDiff
namespace KacLandau

theorem ShortTest.contDiff {u : Velocity → ℝ} (h : ShortTest u) : ContDiff ℝ 1 u := by
  refine contDiff_one_iff_fderiv.mpr ⟨h.d,?_⟩
  have e : fderiv ℝ u = fun x => ∑ i, dx i u x •
      (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ) := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    rw [_root_.sum_apply]
    refine (congrArg (fderiv ℝ u x) (basis_sum y).symm).trans ?_
    simp only [map_sum,map_smul,_root_.smul_apply,smul_eq_mul,dx,dir]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact continuous_finsetSum _ fun i _ => (h.r₁ i).cont.smul continuous_const

def shrink (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem shrink_pos (n) : 0 < shrink n := by unfold shrink; positivity
theorem shrink_le (n) : shrink n ≤ 1 :=
  (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
theorem shrink_lim : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def unitCut : ContDiffBump (0 : Velocity) := ⟨1,2,one_pos,by norm_num⟩

def clip (n : ℕ) (v : Velocity) := unitCut (shrink n • v)

theorem unitCut_smooth : ContDiff ℝ 1 (⇑unitCut) := unitCut.contDiff

theorem clip_smooth (n : ℕ) : ContDiff ℝ 1 (clip n) :=
  unitCut_smooth.comp (f := fun x : Velocity => shrink n • x) (by fun_prop)

theorem clip_support (n : ℕ) : HasCompactSupport (clip n) :=
  unitCut.hasCompactSupport.comp_smul (shrink_pos n).ne'

theorem clip_le (n v) : |clip n v| ≤ 1 := by
  unfold clip
  rw [abs_of_nonneg unitCut.nonneg]
  exact unitCut.le_one

theorem clip_lim (v : Velocity) : Tendsto (fun n => clip n v) atTop (𝓝 1) := by
  have k := unitCut_smooth.continuous.continuousAt.tendsto.comp (shrink_lim.smul_const v)
  have d : unitCut (0 : Velocity) = 1 :=
    unitCut.one_of_mem_closedBall (Metric.mem_closedBall_self unitCut.rIn_pos.le)
  simpa only [zero_smul,d,Function.comp_def,clip] using k

theorem dx_clip (i n v) : dx i (clip n) v =
    shrink n * dx i unitCut (shrink n • v) := by
  let A := shrink n • ContinuousLinearMap.id ℝ Velocity
  refine (dir_comp (basis i) v A (p := fun x => shrink n • x)
    (fun _ => A.hasFDerivAt) (unitCut_smooth.differentiable one_ne_zero)).trans ?_
  simp only [dir,dx,A,_root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem dx_clip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i n v, |dx i (clip n) v| ≤ shrink n * C := by
  obtain ⟨C,h⟩ := (unitCut.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (unitCut_smooth.continuous_fderiv one_ne_zero)
  refine ⟨C,(norm_nonneg _).trans (h 0),fun i n v => ?_⟩
  rw [dx_clip,abs_mul,abs_of_pos (shrink_pos _)]
  apply mul_le_mul_of_nonneg_left _ (shrink_pos n).le
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (⇑unitCut) (shrink n • v)).le_opNorm (basis i)).trans
    (by rw [norm_basis,mul_one]; exact h _)

theorem dx_clip_lim (i v) : Tendsto (fun n => dx i (clip n) v) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := dx_clip_bound
  exact squeeze_zero_norm (fun n => h i n v) (by simpa using shrink_lim.mul_const C)

end KacLandau
end
