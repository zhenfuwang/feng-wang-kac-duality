import KacLandau.OffLine

/-! # Quantitative ellipticity from mass, energy and the density cap -/

noncomputable section
open MeasureTheory Finset
namespace KacLandau

def vecSq (u : Vec) := ∑ i, u i ^ 2
def matSq (H : Mat) := ∑ i, vecSq (H i)

theorem vecSq_nn (u) : 0 ≤ vecSq u := sum_nonneg fun _ _ => sq_nonneg _
theorem matSq_nn (H) : 0 ≤ matSq H := sum_nonneg fun _ _ => vecSq_nn _

theorem kinetic_vec (u : Velocity) : kinetic u = vecSq u.ofLp :=
  EuclideanSpace.real_norm_sq_eq _

def coercivity (γ M : ℝ) := kernelFloor γ (width M) * width M ^ 2 / 12

theorem coercivity_pos (γ : ℝ) {M : ℝ} (h : 1 ≤ M) : 0 < coercivity γ M :=
  div_pos (mul_pos (kernelFloor_pos _ _) (sq_pos_of_pos (width_pos h))) (by norm_num)

variable {P : PDF Velocity} {γ M : ℝ} (v : Velocity)

theorem form_integral (h : Spatial γ P.val) (u : Vec) :
    Integrable (fun w => form (diffusion γ (v-w)) u u) P.prob ∧
    (∫ w, form (diffusion γ (v-w)) u u ∂P.prob) = form (aBar γ P.val v) u u := by
  have a (i j : Axis) :
      Integrable (fun w => diffusion γ (v-w) i j * outer u u i j) P.prob :=
    ((h.ma i j).inner_int h.rap v).mul_const _
  have b (i : Axis) : Integrable (fun w => ∑ j, diffusion γ (v-w) i j * outer u u i j) P.prob :=
    integrable_finsetSum univ fun j _ => a i j
  unfold form contract
  refine ⟨integrable_finsetSum univ (fun i _ => b i),?_⟩
  rw [integral_finsetSum _ fun i _ => b i]
  simp only [integral_finsetSum _ (fun j _ => a _ j),integral_mul_const,aBar,← Mild.inner]

theorem penalty_estimate {S : Set Velocity} (m : MeasurableSet S) (b : P.prob.real S ≤ 1/4)
    (e : NormalEnergy P) {g : Velocity → ℝ} (i : Integrable g P.prob) (n : ∀ z, 0 ≤ g z)
    {K : ℝ} (p : 0 ≤ K) (h : ∀ z, ‖z‖ ≤ 4 → z ∉ S → K ≤ g z) :
    K / 2 ≤ ∫ z, g z ∂P.prob := by
  have j := e.int.div_const (16:ℝ)
  have k : Integrable (S.indicator (1 : Velocity → ℝ)) P.prob :=
    (integrable_const _).indicator m
  have a : Integrable (fun z => 1 - kinetic z / 16) P.prob :=
    (integrable_const (1:ℝ)).sub j
  have t : Integrable (fun z => 1 - kinetic z / 16 - S.indicator 1 z) P.prob := a.sub k
  have u (z : Velocity) : K * (1 - kinetic z / 16 - S.indicator 1 z) ≤ g z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz,Pi.one_apply]
      exact (mul_nonpos_of_nonneg_of_nonpos p (by linarith [kinetic_nn z])).trans (n z)
    rw [Set.indicator_of_notMem hz,sub_zero]
    rcases le_or_gt ‖z‖ 4 with d|d
    · exact (mul_le_of_le_one_right p (by linarith [kinetic_nn z])).trans (h z d hz)
    exact (mul_nonpos_of_nonneg_of_nonpos p (by unfold kinetic; nlinarith)).trans (n z)
  refine le_trans ?_ (integral_mono (t.const_mul K) i u)
  rw [integral_const_mul,integral_sub a k,integral_sub (integrable_const _) j,integral_div,
    e.eq,integral_indicator_one m,integral_const,probReal_univ,one_smul]
  nlinarith

theorem elliptic_vel (h : Spatial γ P.val) (e : NormalEnergy P) (a : 1 ≤ M)
    (b : ∀ᵐ x, P x ≤ M) (u : Velocity) :
    coercivity γ M * br γ v * kinetic u ≤ form (aBar γ P.val v) u.ofLp u.ofLp := by
  by_cases hu : u = 0
  · subst u
    simp [form,contract,outer,kinetic]
  obtain ⟨i,d⟩ := axis_max u
  obtain ⟨j,jb⟩ := exists_ne i
  have s := slab_prob a b jb.symm (line_meas v u i j)
  obtain ⟨k,t⟩ := form_integral v h u.ofLp
  have pos : 0 ≤ kernelFloor γ (width M) * width M ^ 2 / 6 * br γ v * kinetic u := by
    have := kernelFloor_pos γ (width M)
    have := br_pos γ v
    have := kinetic_nn u
    positivity
  have q := penalty_estimate (slab_meas (line_meas v u i j)) s e k
    (fun z => by rw [diffusion_form]; exact mul_nonneg (by positivity) (gram_nn _ _))
    pos (fun z hz hs => off_diffusion v z u γ (width_pos a) hu d hz hs)
  rw [t] at q
  unfold coercivity
  linarith only [q]

theorem elliptic (h : Spatial γ P.val) (e : NormalEnergy P) (a : 1 ≤ M)
    (b : ∀ᵐ x, P x ≤ M) (u : Vec) :
    coercivity γ M * br γ v * vecSq u ≤ form (aBar γ P.val v) u u := by
  simpa only [kinetic_vec,WithLp.ofLp_toLp] using elliptic_vel v h e a b (WithLp.toLp 2 u)

end KacLandau
end
