import KacLandau.HierarchyDirectSymmetry

/-! # The product rule in a single velocity section -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}

def small (D : Velocity → Vec) :=
  ∀ i, Continuous (fun x => D x i) ∧ HasCompactSupport (fun x => D x i)

def logTerm (P : PDF Velocity) (u : Velocity → ℝ) (x : Velocity) : Vec :=
  fun i => u x * (dx i P.val x / P x)

def full (P : PDF Velocity) (u : Velocity → ℝ) (x : Velocity) : Vec :=
  fun i => dx i (fun z => P z * u z) x / P x

def weighted (P : PDF Velocity) (u : Velocity → ℝ) (x : Velocity) := P x * u x

structure Section (γ : ℝ) (P : PDF Velocity) (u : Velocity → ℝ) : Prop where
  ref : Spatial γ P.val
  pos : ∀ x, 0 < P x
  smooth : ContDiff ℝ 2 u
  compact : HasCompactSupport u

variable (s : Section γ P u)

include s
theorem Section.profile : Spatial γ (weighted P u) :=
  ⟨Trace.profile_compact (s.ref.smooth.mul s.smooth) s.compact.mul_left,s.ref.lower,s.ref.upper⟩

theorem Section.gradient : small (grad u) := by
  have r := Trace.profile_compact s.smooth s.compact
  intro i
  exact ⟨(r.dx_diff i).continuous,(s.compact.fderiv ℝ).comp_left
    (g := fun l : Velocity →L[ℝ] ℝ => l (basis i)) (by simp)⟩

theorem Section.log : small (logTerm P u) := by
  intro i
  exact ⟨s.smooth.continuous.mul (((s.ref.dx_diff i).continuous.div s.ref.smooth.continuous
    (fun x => (s.pos x).ne'))),s.compact.mul_right⟩

theorem Section.rule (x : Velocity) (i : Axis) :
    full P u x i = grad u x i + logTerm P u x i := by
  have p := (s.pos x).ne'
  rw [full,dx_mul i x s.ref.diff (s.smooth.differentiable (by decide))]
  unfold grad logTerm
  field_simp

theorem Section.total : small (full P u) := by
  intro i
  simp only [s.rule]
  exact ⟨(s.gradient i).1.add (s.log i).1,(s.gradient i).2.add (s.log i).2⟩

omit s
def cross (γ : ℝ) (D E : Velocity → Vec) (z : Velocity × Velocity) :=
  form (diffusion γ (z.1-z.2)) (D z.1) (E z.2)

def push (γ : ℝ) (D : Velocity → Vec) (u : Velocity → ℝ) (z : Velocity × Velocity) :=
  dot (drift γ (z.1-z.2)) (D z.1) * u z.2

variable {D E : Velocity → Vec}

theorem component {g : Velocity → ℝ} (a : Mild g) (p : Rapid P.val)
    {F H : Velocity → ℝ} (d : Continuous F) (k : HasCompactSupport F)
    (e : Continuous H) (l : HasCompactSupport H) :
    Integrable (fun z : Velocity × Velocity => g (z.1-z.2) * (F z.1 * H z.2))
      (P.prob.prod P.prob) := by
  obtain ⟨B,f⟩ := k.exists_bound_of_continuous d
  obtain ⟨C,h⟩ := l.exists_bound_of_continuous e
  have i := a.pair p (growth_const 1)
  simp only [mul_one] at i
  exact i.mul_bdd ((d.comp continuous_fst).mul (e.comp continuous_snd)).aestronglyMeasurable
    (c := B*C) (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul (f _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (f 0)))

theorem cross_int (p : Spatial γ P.val) (d : small D) (e : small E) :
    Integrable (cross γ D E) (P.prob.prod P.prob) := by
  unfold cross form contract KacLandau.outer
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    component (p.ma i j) p.rap (d i).1 (d i).2 (e j).1 (e j).2

include s in
theorem Section.push_int (d : small D) :
    Integrable (push γ D u) (P.prob.prod P.prob) := by
  unfold push dot
  simp only [sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    component (s.ref.mb i) s.ref.rap (d i).1 (d i).2 s.smooth.continuous s.compact

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
