import KacLandau.ParabolicPowers
import KacLandau.HierarchyMollWeak
import KacLandau.PolynomialOrbit

/-! # Compactly supported spatial weak derivatives -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

structure CoreTest (ψ : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ

structure Localized (u : Config n → ℝ) : Prop where
  lp : MemLp u 2 volume
  compact : HasCompactSupport u

def WeakDir (a : Config n) (u v : Config n → ℝ) : Prop :=
  ∀ ψ, CoreTest ψ → (∫ x, v x * ψ x) = -∫ x, u x * dir a ψ x

theorem dir_smooth (a : Config n) (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dir a ψ) :=
  (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem CoreTest.one (h : CoreTest ψ) : ContDiff ℝ 1 ψ := h.smooth.of_le (by simp)
theorem CoreTest.two (h : CoreTest ψ) : ContDiff ℝ 2 ψ := h.smooth.of_le (by simp)
theorem CoreTest.diff (h : CoreTest ψ) : Differentiable ℝ ψ := h.smooth.differentiable (by simp)

theorem CoreTest.lp (h : CoreTest ψ) : MemLp ψ 2 volume :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

theorem CoreTest.der (h : CoreTest ψ) (a : Config n) : CoreTest (dir a ψ) :=
  ⟨dir_smooth _ h.smooth,dir_compact _ h.compact⟩

theorem CoreTest.mul (h : CoreTest ψ) (d : ContDiff ℝ ∞ g) :
    CoreTest (fun x => g x * ψ x) :=
  ⟨d.mul h.smooth,h.compact.mul_left⟩

theorem dir_swap (h : CoreTest ψ) (a b : Config n) :
    dir a (dir b ψ) = dir b (dir a ψ) := by
  funext x
  rw [dir_dir _ _ _ h.two,dir_dir _ _ _ h.two]
  exact h.smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem neighborhood (h : HasCompactSupport u) :
    ∃ χ : Config n → ℝ, CoreTest χ ∧ (∀ x, 0 ≤ χ x) ∧
      ∀ x ∈ tsupport u, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨M,z⟩ := h.bddAbove_image (energy_smooth (n := n)).continuous.continuousOn
  obtain ⟨m,p⟩ := exists_nat_gt M
  refine ⟨shellCut m,⟨(shellBump m).contDiff.comp energy_smooth,shellCut_support _⟩,
    shellCut_nn _,fun x hx => ?_⟩
  have l : energy x < (m:ℝ) := lt_of_le_of_lt (z (mem_image_of_mem _ hx)) p
  filter_upwards [(energy_smooth.continuous.continuousAt (x := x)).eventually
    (gt_mem_nhds l)] with y hy
  refine (shellBump m).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  exact (show energy y < (m:ℝ) from hy).le.trans (le_add_of_nonneg_right zero_le_one)

theorem localized_mul (p : MemLp u 2 volume) (h : CoreTest ψ) :
    Localized (fun x => ψ x * u x) :=
  ⟨p.mul (h.smooth.continuous.memLp_of_hasCompactSupport (p := ⊤) h.compact),h.compact.mul_right⟩

theorem Localized.int (p : Localized u) : Integrable u := by
  obtain ⟨χ,h,_,e⟩ := neighborhood p.compact
  refine (h.lp.integrable_mul p.lp).congr (ae_of_all _ fun x => ?_)
  by_cases q : u x = 0
  · simp [q]
  rw [Pi.mul_apply,(e x (subset_tsupport _ q)).eq_of_nhds,one_mul]

theorem Localized.mul (p : Localized u) (h : ContDiff ℝ ∞ g) :
    Localized (fun x => g x * u x) := by
  obtain ⟨χ,d,_,e⟩ := neighborhood p.compact
  convert localized_mul p.lp (d.mul h) using 1
  funext x
  by_cases q : u x = 0
  · simp [q]
  rw [(e x (subset_tsupport _ q)).eq_of_nhds,mul_one]

theorem WeakDir.localize (h : WeakDir a u v) (l : HasCompactSupport u)
    (m : MemLp v 2 volume) : ∃ w, Localized w ∧ WeakDir a u w := by
  obtain ⟨χ,d,_,e⟩ := neighborhood l
  refine ⟨_,localized_mul m d,fun ψ r => ?_⟩
  simp_rw [mul_assoc (χ _) (v _) _,mul_left_comm (χ _) (v _) _]
  rw [h _ (r.mul d.smooth)]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases q : u x = 0
  · simp [q]
  have y := e x (subset_tsupport _ q)
  have j : dir a χ x = 0 := by unfold dir; rw [y.fderiv_eq]; simp
  dsimp only
  rw [dir_mul _ _ d.diff r.diff,j,y.eq_of_nhds,one_mul,mul_zero,add_zero]

end KacLandau.Parabolic.Interior
end
