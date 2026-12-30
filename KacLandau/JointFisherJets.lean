import KacLandau.JointFisherSteps

/-! # Differentiation in the common-velocity direction -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open Finset
variable (γ : ℝ) (m k : ℕ)
variable {u : Velocity} {f g f' g' : Config n → ℝ}

def shift (n : ℕ) (u : Velocity) : Config n := fun _ => u

structure Jet (u : Velocity) (f g : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  support : HasCompactSupport f
  applied : ∀ x, dir (shift n u) f x = g x

namespace Jet

theorem plus (h : Jet u f g) (r : Jet u f' g') :
    Jet u (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨h.smooth.add r.smooth,h.support.add r.support,fun x => ?_⟩
  rw [dir_add _ _ (h.smooth.differentiable (by decide)) (r.smooth.differentiable (by decide)),
    h.applied,r.applied]

theorem weighted {w : Config n → ℝ} (h : Jet u f g) (d : ContDiff ℝ 1 w)
    (a : ∀ x, dir (shift n u) w x = 0) :
    Jet u (fun x => w x * f x) (fun x => w x * g x) := by
  refine ⟨d.mul h.smooth,h.support.mul_left,fun x => ?_⟩
  rw [dir_mul _ _ (d.differentiable (by decide)) (h.smooth.differentiable (by decide)),
    h.applied,a,mul_zero,add_zero]

theorem times (h : Jet u f g) (a : ℝ) : Jet u (fun x => a * f x) (fun x => a * g x) :=
  h.weighted contDiff_const (fun x => by simp [dir])

theorem sum {ι : Type*} [Fintype ι] {F G : ι → Config n → ℝ}
    (h : ∀ i, Jet u (F i) (G i)) :
    Jet u (fun x => ∑ i, F i x) (fun x => ∑ i, G i x) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨contDiff_const,HasCompactSupport.zero,by simp [dir]⟩
  | @insert a s r ih =>
    simp only [sum_insert r]
    exact (h a).plus ih

theorem rotated (h : Jet u f g) (l : Label n) (t : ℝ) :
    Jet u (fun x => f (hit l t x)) (fun x => g (hit l t x)) := by
  let A := (collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 t).toContinuousLinearEquiv
  have e : A (shift n u) = shift n u := by
    change hit l t (shift n u) = _
    simp [hit,collide,push,shift]
  refine ⟨h.smooth.comp A.contDiff,h.support.comp_homeomorph A.toHomeomorph,fun x => ?_⟩
  change dir _ (fun y => f (A y)) x = g (A x)
  rw [dir_comp _ _ A.toContinuousLinearMap (fun _ => A.hasFDerivAt)
    (h.smooth.differentiable (by decide))]
  change dir (A (shift n u)) f (A x) = _
  rw [e,h.applied]

theorem edge (h : Jet u f g) (l : Label n) :
    Jet u ((smoothEdge γ m k l).delta f) ((smoothEdge γ m k l).delta g) := by
  let R : Config n →L[ℝ] Velocity :=
    (ContinuousLinearMap.proj l.1 : Config n →L[ℝ] Velocity) -
    (ContinuousLinearMap.proj l.2.1 : Config n →L[ℝ] Velocity)
  have b : Jet u
      (fun x => f (hit l (radius m) x) + f (hit l (-radius m) x) - 2 * f x)
      (fun x => g (hit l (radius m) x) + g (hit l (-radius m) x) - 2 * g x) := by
    simpa only [neg_mul,sub_eq_add_neg] using
      ((h.rotated l (radius m)).plus (h.rotated l (-radius m))).plus (h.times (-2))
  let W (z : Velocity) := reserve n * (radius m * smoothFreq γ m k z)
  have d : ContDiff ℝ 1 W := contDiff_const.mul (contDiff_const.mul (freq_smooth γ m k))
  refine b.weighted (d.comp R.contDiff) (fun x => ?_)
  change dir _ (fun y => W (R y)) x = _
  rw [dir_comp _ _ R (fun _ => R.hasFDerivAt) (d.differentiable (by decide))]
  simp [dir,R,shift]

theorem step (h : Jet u f g) :
    Jet u ((smoothBatch γ m k n).apply f) ((smoothBatch γ m k n).apply g) :=
  h.plus (sum (fun l : Label n => h.edge γ m k l))

end Jet
end JointFisher.Center

end KacLandau
end
