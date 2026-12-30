import KacLandau.JointFisherFields

/-! # Existence of the full weak score vector at finite joint information -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open scoped RealInnerProductSpace

namespace Field

def zero (n : ℕ) : Field n := ⟨0,contDiff_const,HasCompactSupport.zero⟩

def plus (u v : Field n) : Field n :=
  ⟨fun x => u.val x + v.val x,u.smooth.add v.smooth,u.support.add v.support⟩

def scale (r : ℝ) (u : Field n) : Field n :=
  ⟨fun x => r • u.val x,(show ContDiff ℝ 1 (fun _ : Config n => r) from contDiff_const).smul u.smooth,
    u.support.comp_left (g := fun x => r • x) (smul_zero _)⟩

variable (P : PDF (Config n)) (u v : Field n)

theorem zero_image : (zero n).image P = 0 := by
  apply Lp.ext
  filter_upwards [(zero n).image_ae P,Lp.coeFn_zero (Vec n) 2 P.prob] with x a b
  rw [a,b]
  exact map_zero _

theorem zero_average : (zero n).average P = 0 := by
  simp [average,div,zero]

theorem plus_image : (plus u v).image P = u.image P + v.image P := by
  apply Lp.ext
  filter_upwards [(plus u v).image_ae P,Lp.coeFn_add (u.image P) (v.image P),
    u.image_ae P,v.image_ae P] with x a b c d
  rw [a,b,Pi.add_apply,c,d]
  exact map_add _ _ _

theorem plus_average : (plus u v).average P = u.average P + v.average P := by
  have e (x) : div (plus u v) x = div u x + div v x := by
    unfold div plus
    dsimp only
    rw [fderiv_fun_add (u.smooth.differentiable (by decide) x)
      (v.smooth.differentiable (by decide) x)]
    exact map_add (LinearMap.trace ℝ (Config n)) _ _
  simp only [average,e,integral_add (u.div_int P) (v.div_int P)]

theorem scale_image (r : ℝ) : (scale r u).image P = r • u.image P := by
  apply Lp.ext
  filter_upwards [(scale r u).image_ae P,Lp.coeFn_smul r (u.image P),u.image_ae P] with x a b c
  rw [a,b,Pi.smul_apply,c]
  exact map_smul flatten r (u.val x)

theorem scale_average (r : ℝ) : (scale r u).average P = r * u.average P := by
  have e (x) : div (scale r u) x = r * div u x := by
    unfold div scale
    dsimp only
    rw [fderiv_fun_const_smul (u.smooth.differentiable (by decide) x)]
    exact map_smul (LinearMap.trace ℝ (Config n)) r _
  simp only [average,e,integral_const_mul]

end Field

/-- Distributional identity for the spatial logarithmic gradient of the
joint density. The vector lives in L² of the joint probability measure. -/
def WeakScore (P : PDF (Config n)) (w : Scores P) : Prop :=
  ∀ v : Field n, ⟪w,v.image P⟫ = -v.average P

theorem weak_of_finite (h : P.jointFisher ≠ ⊤) :
    ∃ w : Scores P, WeakScore P w ∧ ‖w‖^2 ≤ P.jointFisher.toReal := by
  have b (v : Field n) : 2 * v.average P - ‖v.image P‖^2 ≤ P.jointFisher.toReal := by
    rw [← v.objective P]
    exact le v h
  obtain ⟨w,k,y⟩ := Barrier.Entropy.score_of_variational
    (fun v : Field n => v.image P) (fun v => v.average P)
    (Field.zero n) (Field.zero_image P) (Field.zero_average P)
    (fun u v => ⟨u.plus v,Field.plus_image P u v,Field.plus_average P u v⟩)
    (fun r u => ⟨Field.scale r u,Field.scale_image P u r,Field.scale_average P u r⟩) b
  refine ⟨-w,fun v => ?_,by simpa using k⟩
  rw [inner_neg_left,y]

end JointFisher

end KacLandau
end
