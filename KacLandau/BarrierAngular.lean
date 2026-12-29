import KacLandau.BarrierMass

/-! # Symmetry of the angular part on bounded energy shells -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier

variable {n : ℕ} {φ ψ w : Config n → ℝ}
  (l : Label n) (R : ℝ)

/-- The collision maps preserve volume restricted to any energy shell. -/
theorem hit_restrict (s : ℝ) :
    MeasurePreserving (hit l s) (volume.restrict (shell n R)) (volume.restrict (shell n R)) := by
  have h : MeasurePreserving (hit l s) := collide_mp _ _ _ _ _
  have e : hit l s ⁻¹' shell n R = shell n R := by ext; simp [shell]
  simpa only [e] using h.restrict_preimage (shell_compact n R).measurableSet

private theorem orbit_int (p : Continuous φ) (q : Continuous ψ) (h : Continuous w) (s : ℝ) :
    IntegrableOn (fun x => w x * φ x * orbit l ψ x s) (shell n R) := by
  have c : Continuous (hit l s) := continuous_collide _ _ _ _ _
  exact ContinuousOn.integrableOn_compact (shell_compact _ _)
    (((h.mul p).mul (q.comp c)).continuousOn)

private theorem center_expand (p : Continuous φ) (q : Continuous ψ) (h : Continuous w) (s : ℝ) :
    (∫ x in shell n R, w x * φ x * centered (orbit l ψ x) s) =
      ((∫ x in shell n R, w x * φ x * orbit l ψ x s) +
       (∫ x in shell n R, w x * φ x * orbit l ψ x (-s)) -
       2 * (∫ x in shell n R, w x * φ x * orbit l ψ x 0)) / s^2 := by
  have i (t : ℝ) := (orbit_int l R p q h t).integrable
  have e (x : Config n) : w x * φ x * centered (orbit l ψ x) s =
      (w x * φ x * orbit l ψ x s + w x * φ x * orbit l ψ x (-s) -
        2 * (w x * φ x * orbit l ψ x 0)) / s^2 := by unfold centered; ring
  simp_rw [e]
  erw [integral_div,integral_sub ((i s).add (i (-s))) ((i 0).const_mul 2),
    integral_add (i s) (i (-s)),integral_const_mul]

private theorem center_limit (p : Continuous φ) (q : ContDiff ℝ 2 ψ) (h : Continuous w) :
    Tendsto (fun j => ∫ x in shell n R, w x * φ x * centered (orbit l ψ x) (radius j))
      atTop (𝓝 (∫ x in shell n R, w x * φ x * angular l ψ x)) := by
  obtain ⟨C,c⟩ := (shell_compact n R).exists_bound_of_continuousOn
    (curvature_cont l ψ q).continuousOn
  obtain ⟨B,b⟩ := (shell_compact n R).exists_bound_of_continuousOn (h.mul p).continuousOn
  have k (x : Config n) := chain_twice l ψ x q
  refine tendsto_integral_of_dominated_convergence (fun _ => B*C) (fun j => ?_)
    (integrableOn_const (shell_compact n R).measure_lt_top.ne) (fun j => ?_)
    (ae_of_all _ fun x => ?_)
  · have a (s : ℝ) : Continuous (fun x => orbit l ψ x s) :=
      q.continuous.comp (show Continuous (hit l s) from continuous_collide _ _ _ _ _)
    exact ((h.mul p).mul (((a _).add (a _)).sub ((a _).const_mul 2) |>.div_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (shell_compact n R).measurableSet] with x hx
    obtain ⟨s,_,e⟩ := centered_exists (k x).first (k x).second (radius_pos j)
    have hxs : hit l s x ∈ shell n R := by simpa only [shell,mem_ofPred_eq,scale_hit_energy] using hx
    rw [norm_mul,e]
    exact mul_le_mul (b x hx) (c _ hxs) (norm_nonneg _) ((norm_nonneg _).trans (b x hx))
  rw [angular,(k x).eq]
  exact (centered_lim (k x).first (k x).second (k x).cont).const_mul _

/-- Reversing the angle in the binary collision allows the angular derivative
to be moved between the two factors, including a collision-invariant weight. -/
theorem angular_symmetry (p : ContDiff ℝ 2 φ) (q : ContDiff ℝ 2 ψ)
    (h : Continuous w) (inv : ∀ s x, w (hit l s x) = w x) :
    (∫ x in shell n R, w x * φ x * angular l ψ x) =
      ∫ x in shell n R, w x * ψ x * angular l φ x := by
  have z (s : ℝ) : (∫ x in shell n R, w x * φ x * orbit l ψ x s) =
      ∫ x in shell n R, w x * ψ x * orbit l φ x (-s) := by
    rw [← mp_int (hit_restrict l R s) (orbit_int l R q.continuous p.continuous h (-s))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inv]
    simp only [orbit,hit,collide_inv]
    ring
  refine tendsto_nhds_unique (center_limit l R p.continuous q h)
    ((center_limit l R q.continuous p h).congr (fun j => ?_))
  rw [center_expand l R q.continuous p.continuous h,
    center_expand l R p.continuous q.continuous h,z,z,z,neg_neg,neg_zero,add_comm]

end KacLandau.Barrier
end
