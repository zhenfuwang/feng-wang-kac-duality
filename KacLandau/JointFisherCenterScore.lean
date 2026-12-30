import KacLandau.JointFisherCenterLimit

/-! # Riesz representation for the common-velocity score -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher.Center
open scoped RealInnerProductSpace
variable {u : Velocity}

abbrev ScalarScore (P : PDF (Config n)) := Lp ℝ 2 P.prob

namespace Probe
variable (P : PDF (Config n)) (v w : Probe u n)

theorem mem : MemLp v.test 2 P.prob :=
  v.ok.smooth.continuous.memLp_of_hasCompactSupport v.ok.support

def image : ScalarScore P := (v.mem P).toLp _

theorem image_ae : (v.image P : Config n → ℝ) =ᵐ[P.prob] v.test := (v.mem P).coeFn_toLp

theorem slope_int : Integrable v.slope P.prob := by
  rw [← funext v.ok.applied]
  exact ((v.ok.smooth.continuous_fderiv (by decide)).clm_apply continuous_const)
    |>.integrable_of_hasCompactSupport (v.ok.support.fderiv_apply ℝ _)

def average := ∫ x, v.slope x ∂P.prob

theorem objective : (∫ x, payoff v.test v.slope x ∂P.prob) =
    2 * v.average P - ‖v.image P‖^2 := by
  have e : ‖v.image P‖^2 = ∫ x, (v.test x)^2 ∂P.prob := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [v.image_ae P] with x hx
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have i := (memLp_two_iff_integrable_sq (v.mem P).1).mp (v.mem P)
  rw [e,average]
  simp only [payoff,integral_sub ((v.slope_int P).const_mul 2) i,integral_const_mul]

def zero : Probe u n := ⟨0,0,contDiff_const,HasCompactSupport.zero,by simp [dir]⟩

theorem zero_image : (zero (u := u) (n := n)).image P = 0 := by
  apply Lp.ext
  filter_upwards [(zero (u := u)).image_ae P,Lp.coeFn_zero ℝ 2 P.prob] with x a b
  rw [a,b]
  rfl

theorem plus : ∃ z : Probe u n, z.image P = v.image P + w.image P ∧
    z.average P = v.average P + w.average P := by
  let z : Probe u n := ⟨_,_,v.ok.plus w.ok⟩
  refine ⟨z,?_,integral_add (v.slope_int P) (w.slope_int P)⟩
  apply Lp.ext
  filter_upwards [z.image_ae P,Lp.coeFn_add (v.image P) (w.image P),v.image_ae P,
    w.image_ae P] with x a b c d
  rw [a,b,Pi.add_apply,c,d]

theorem times (a : ℝ) : ∃ z : Probe u n, z.image P = a • v.image P ∧
    z.average P = a * v.average P := by
  let z : Probe u n := ⟨_,_,v.ok.times a⟩
  refine ⟨z,?_,integral_const_mul _ _⟩
  apply Lp.ext
  filter_upwards [z.image_ae P,Lp.coeFn_smul a (v.image P),v.image_ae P] with x b c d
  rw [b,c,Pi.smul_apply,d]
  rfl

end Probe

def IsScore (P : PDF (Config n)) (u : Velocity) (w : ScalarScore P) : Prop :=
  ∀ v : Probe u n, ⟪w,v.image P⟫ = -v.average P

theorem score (b : P.shiftFisher u ≠ ⊤) :
    ∃ w : ScalarScore P, IsScore P u w ∧ ‖w‖^2 ≤ (P.shiftFisher u).toReal := by
  have l (v : Probe u n) : 2 * v.average P - ‖v.image P‖^2 ≤ (P.shiftFisher u).toReal := by
    rw [← v.objective P]
    exact v.ok.le b
  obtain ⟨w,k,y⟩ := Barrier.Entropy.score_of_variational
    (fun v : Probe u n => v.image P) (fun v => v.average P)
    Probe.zero (Probe.zero_image P) (by simp [Probe.zero,Probe.average])
    (Probe.plus P) (fun a v => v.times P a) l
  refine ⟨-w,fun v => ?_,by simpa using k⟩
  rw [inner_neg_left,y]

end JointFisher.Center

end KacLandau
end
