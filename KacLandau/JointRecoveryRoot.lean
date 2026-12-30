import KacLandau.JointRecoveryRootParts

/-! # Weak gradients of square roots of arbitrary joint laws at finite Fisher information -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology ContDiff
namespace KacLandau.JointFisher.Recovery
open Barrier Angular.Full
variable {n : ℕ} {γ ε T M t : ℝ} {φ : Config n → ℝ} {P : ℕ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)} {P₀ : PDF (Config n)} {G : ℝ → PDF (Config n)}
    {r : ℕ → ℝ}

open MaxwellMolecules
open scoped RealInnerProductSpace
variable {R Q : PDF (Config n)} {w : Scores R}


open Hierarchy.Bridge.Moll (Strong)

theorem component (w : Scores R) (i : Index n) :
    MemLp (fun x => weighted R w x i) 2 volume :=
  (score_mem w).mono (((PiLp.continuous_apply 2 (fun _ : Index n => ℝ) i).comp_aestronglyMeasurable
    (score_mem w).1)) (ae_of_all _ fun x => PiLp.norm_apply_le (weighted R w x) i)

theorem component_limit (h : WeakScore R w)
    {z : ∀ m, Scores (approxLaw R m)} (j : ∀ m, WeakScore (approxLaw R m) (z m))
    (i : Index n) : Strong volume (fun m x => weighted (approxLaw R m) (z m) x i)
      (fun x => weighted R w x i) := by
  refine ⟨fun m => component (z m) i,component _ _,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_)
    (strong_score h j)
  have l := (score_mem (z m)).sub (score_mem w)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm l.1).mp l) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le
    (weighted (approxLaw R m) (z m) x - weighted R w x) i) 2

theorem root_identity (h : WeakScore R w)
    (i : Index n) (d : ContDiff ℝ 1 φ) (c : HasCompactSupport φ) :
    2 * (∫ x, root R x * fderiv ℝ φ x (unit i)) =
      -(∫ x, weighted R w x i * φ x) := by
  have a : R.jointFisher ≠ ⊤ := by rw [h.eq]; exact ENNReal.ofReal_ne_top
  choose z j using fun m => finite_iff.mp (finite_approximation a m)
  have k : HasCompactSupport (fun x => fderiv ℝ φ x (unit i)) :=
    (c.fderiv ℝ).comp_left (g := fun A : Config n →L[ℝ] ℝ => A (unit i)) rfl
  have q : Strong volume (fun m => root (approxLaw R m)) (root R) :=
    ⟨fun _ => root_mem _,root_mem _,roots_limit R⟩
  have r := q.pair (Strong.const (((d.continuous_fderiv (by decide)).clm_apply
    continuous_const).memLp_of_hasCompactSupport k))
  have u := (component_limit h j i).pair (Strong.const (d.continuous.memLp_of_hasCompactSupport c))
  refine tendsto_nhds_unique (r.const_mul 2) (u.neg.congr fun m => ?_)
  obtain ⟨b,_,p,l⟩ := law_gaussian R m
  have e (x) : 0 < approxLaw R m x :=
    (mul_pos p (Appendix.Restart.gauss_pos x)).trans_le (l x).1
  exact (root_parts (j m) ((law_smooth R m).of_le (by norm_cast)) e i d c).symm

/-- The joint information equals four times the squared L² norm of a full spatial
weak gradient of the square root. Neither positivity nor symmetry is required. -/
theorem weak_root (a : R.jointFisher ≠ ⊤) :
    ∃ D : Config n → JointFisher.Vec n, MemLp D 2 volume ∧
      R.jointFisher = ENNReal.ofReal (4 * ∫ x, ‖D x‖^2) ∧
      ∀ (i : Index n) (ψ : Config n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        (∫ x, √(R x) * fderiv ℝ ψ x (unit i)) = -∫ x, D x i * ψ x := by
  obtain ⟨w,h⟩ := finite_iff.mp a
  refine ⟨fun x => (1/2:ℝ) • weighted R w x,(score_mem w).const_smul (1/2:ℝ),?_,?_⟩
  · simp only [norm_smul,mul_pow,integral_const_mul,weighted_fisher h]
    rw [show 4 * (‖(1/2:ℝ)‖ ^ 2 * R.jointFisher.toReal) = R.jointFisher.toReal by
      rw [Real.norm_eq_abs,sq_abs]; ring,
      ENNReal.ofReal_toReal a]
  intro i ψ d c
  have b := root_identity h i d c
  change (∫ x, root R x * fderiv ℝ ψ x (unit i)) = -∫ x, 1/2 * weighted R w x i * ψ x
  simp only [mul_assoc,integral_const_mul]
  linarith only [b]

end KacLandau.JointFisher.Recovery
end
