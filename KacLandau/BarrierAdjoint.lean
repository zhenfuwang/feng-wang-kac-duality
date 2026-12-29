import KacLandau.BarrierAngular
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Moving the full regularized generator to a compact test function -/

noncomputable section
open Set MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {φ ψ : Config n → ℝ} {γ ε : ℝ} {χ : ℝ → ℝ}

private theorem dir_compact (u : Config n) (k : HasCompactSupport φ) :
    HasCompactSupport (dir u φ) :=
  (k.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A u) (by simp)

private theorem dd_cont (u : Config n) (d : ContDiff ℝ 2 φ) :
    Continuous (dd u u φ) := by
  have e := (d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  exact (e.clm_apply continuous_const).clm_apply continuous_const

private theorem dd_compact (u : Config n) (k : HasCompactSupport φ) :
    HasCompactSupport (dd u u φ) :=
  ((k.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : Config n →L[ℝ] Config n →L[ℝ] ℝ => A u u) (by simp)

theorem laplacian_symmetry (p : ContDiff ℝ 2 φ) (q : ContDiff ℝ 2 ψ) (k : HasCompactSupport φ) :
    (∫ x, φ x * laplacian ψ x) = ∫ x, ψ x * laplacian φ x := by
  have i (u : Config n) : Integrable (fun x => φ x * dd u u ψ x) :=
    (p.continuous.mul (dd_cont u q)).integrable_of_hasCompactSupport k.mul_right
  have j (u : Config n) : Integrable (fun x => ψ x * dd u u φ x) :=
    (q.continuous.mul (dd_cont u p)).integrable_of_hasCompactSupport (dd_compact u k).mul_left
  have a (u : Config n) : (∫ x, φ x * dd u u ψ x) = ∫ x, ψ x * dd u u φ x := by
    have b := dir_d u p
    have c := dir_d u q
    have m : Integrable (fun x => dir u φ x * dir u ψ x) :=
      (b.continuous.mul c.continuous).integrable_of_hasCompactSupport (dir_compact u k).mul_right
    have m' : Integrable (fun x => dir u ψ x * dir u φ x) :=
      (c.continuous.mul b.continuous).integrable_of_hasCompactSupport (dir_compact u k).mul_left
    have f : Integrable (fun x => φ x * dir u ψ x) :=
      (p.continuous.mul c.continuous).integrable_of_hasCompactSupport k.mul_right
    have g : Integrable (fun x => ψ x * dir u φ x) :=
      (q.continuous.mul b.continuous).integrable_of_hasCompactSupport (dir_compact u k).mul_left
    have z : Integrable (fun x => φ x * dir u (dir u ψ) x) := by
      simp_rw [dir_dir _ _ _ q]; exact i u
    have y : Integrable (fun x => ψ x * dir u (dir u φ) x) := by
      simp_rw [dir_dir _ _ _ p]; exact j u
    have r := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := u) m z f
      (fun x _ => p.differentiable (by decide) x) (fun x _ => c.differentiable one_ne_zero x)
    have s := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := u) m' y g
      (fun x _ => q.differentiable (by decide) x) (fun x _ => b.differentiable one_ne_zero x)
    change (∫ x, φ x * dir u (dir u ψ) x) = -∫ x, dir u φ x * dir u ψ x at r
    change (∫ x, ψ x * dir u (dir u φ) x) = -∫ x, dir u ψ x * dir u φ x at s
    simp_rw [dir_dir _ _ _ q] at r
    simp_rw [dir_dir _ _ _ p,mul_comm (dir u ψ _)] at s
    exact r.trans s.symm
  let v (i : Fin n) (a : Axis) := (Pi.single i (basis a) : Config n)
  have e (f : Config n → ℝ) (x : Config n) :
      laplacian f x = ∑ i, ∑ b, dd (v i b) (v i b) f x := rfl
  simp only [e,mul_sum]
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun b _ => i (v l b))),
    integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun b _ => j (v l b)))]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ (fun b _ => i (v l b)),integral_finsetSum _ (fun b _ => j (v l b))]
  exact sum_congr rfl fun b _ => a (v l b)

def rate (γ ε : ℝ) (χ : ℝ → ℝ) (l : Label n) (x : Config n) :=
  χ (‖rel l x‖ / ε) * ‖rel l x‖ ^ γ / n

theorem rate_cont (γ : ℝ) (hε : 0 < ε) (c : Continuous χ)
    (z : ∀ r ≤ 1, 0 ≤ r → χ r = 0) (l : Label n) : Continuous (rate γ ε χ l) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases e : ‖rel l x‖ = 0
  · have a : ‖rel l x‖ < ε := e.trans_lt hε
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(rel_cont l).norm.continuousAt.eventually (gt_mem_nhds a)] with y hy
    rw [rate,z _ ((div_le_one hε).mpr (le_of_lt hy)) (div_nonneg (norm_nonneg _) hε.le),
      zero_mul,zero_div]
  exact (((c.comp ((rel_cont l).norm.div_const _)).continuousAt.mul
    ((rel_cont l).norm.continuousAt.rpow_const (Or.inl e))).div_const _)

theorem angular_cont (l : Label n) (p : ContDiff ℝ 2 φ) : Continuous (angular l φ) := by
  rw [show angular l φ = curvature l φ from funext fun x => angular_eq _ _ x p]
  exact curvature_cont _ _ p

theorem angular_zero (l : Label n) (p : ContDiff ℝ 2 φ) {x : Config n}
    (h : x ∉ tsupport φ) : angular l φ x = 0 := by
  have e : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => h (tsupport_fderiv_subset ℝ hx))
  have f : fderiv ℝ (fderiv ℝ φ) x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hx => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hx)))
  simp [angular_eq _ _ _ p,curvature,e,f]

theorem angular_compact (l : Label n) (p : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    HasCompactSupport (angular l φ) :=
  HasCompactSupport.intro k.isCompact (fun _ h => angular_zero l p h)

theorem rate_symmetry (l : Label n) (h : Continuous (rate γ ε χ l))
    (p : ContDiff ℝ 2 φ) (q : ContDiff ℝ 2 ψ) (k : HasCompactSupport φ) :
    (∫ x, rate γ ε χ l x * φ x * angular l ψ x) =
      ∫ x, rate γ ε χ l x * ψ x * angular l φ x := by
  obtain ⟨R,r⟩ := k.isCompact.bddAbove_image energy_cont.continuousOn
  have e (x : Config n) (hx : x ∉ shell n R) : x ∉ tsupport φ :=
    fun y => hx (r (mem_image_of_mem energy y))
  have a := angular_symmetry l R p q h (fun s x => by simp [rate])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (e x hx),mul_zero,zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [angular_zero l p (e x hx),mul_zero])] at a
  exact a

end KacLandau.Barrier
end
