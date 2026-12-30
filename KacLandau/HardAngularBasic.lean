import KacLandau.AppendixInitialLimit
import KacLandau.ShellCut

/-! # Two-particle probes of the hard cutoff

The squared relative speed and total kinetic energy are smooth first integrals
of every binary rotation. Multiplying their functions by a trace-free quadratic
detects an angular component even for exchangeable laws.
-/

noncomputable section
open scoped ContDiff
namespace KacLandau.Hard

def z (x : Config 2) : Velocity := x 0 - x 1

def s (x : Config 2) : ℝ := ‖z x‖ ^ 2

def A (x : Config 2) : ℝ := (z x 0)^2 - (z x 1)^2

def radial (κ B : ℝ → ℝ) (x : Config 2) : ℝ := κ (energy x) * B (s x)

def quad (κ B : ℝ → ℝ) (x : Config 2) : ℝ := κ (energy x) * B (s x) * A x

/-- The collision term at unit cutoff scale, with the heat term subtracted. -/
def L0 (φ : Config 2 → ℝ) (x : Config 2) : ℝ :=
  Barrier.regularized (-3) 1 Appendix.cutoffProfile 2 φ x - Barrier.laplacian φ x

theorem z_smooth : ContDiff ℝ ∞ z := by unfold z; fun_prop

theorem s_smooth : ContDiff ℝ ∞ s := z_smooth.norm_sq ℝ

theorem A_smooth : ContDiff ℝ ∞ A := by
  have d (a : Axis) : ContDiff ℝ ∞ (fun x => z x a) :=
    (EuclideanSpace.proj a : Velocity →L[ℝ] ℝ).contDiff.comp z_smooth
  exact ((d 0).pow 2).sub ((d 1).pow 2)

variable {κ B : ℝ → ℝ}

theorem energy_compact (k : HasCompactSupport κ) :
    HasCompactSupport (fun x : Config 2 => κ (energy x)) := by
  obtain ⟨R,h⟩ := k.isCompact.bddAbove
  refine HasCompactSupport.intro (shell_compact 2 R) fun x hx => ?_
  by_contra a
  exact hx (h (subset_tsupport _ (show energy x ∈ Function.support κ from a)))

theorem radial_smooth (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (radial κ B) :=
  (d.comp energy_smooth).mul (b.comp s_smooth)

theorem radial_compact (k : HasCompactSupport κ) (B : ℝ → ℝ) :
    HasCompactSupport (radial κ B) :=
  (energy_compact k).mul_right

theorem quad_smooth (d : ContDiff ℝ ∞ κ) (b : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (quad κ B) :=
  (radial_smooth d b).mul A_smooth

theorem quad_compact (k : HasCompactSupport κ) (B : ℝ → ℝ) :
    HasCompactSupport (quad κ B) :=
  (radial_compact k B).mul_right

end KacLandau.Hard
end
