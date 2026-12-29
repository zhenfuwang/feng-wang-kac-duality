import KacLandau.ClosedMoments
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Density of polynomials on compact energy shells -/

noncomputable section
open MeasureTheory Finset Set
namespace KacLandau.MaxwellMolecules

variable {n : ℕ}

inductive Poly : (Config n → ℝ) → Prop where
  | basic {I : Type} [Fintype I] (u : I → Index n) : Poly (mono u)
  | add {f g} : Poly f → Poly g → Poly (f + g)
  | scale (a : ℝ) {f} : Poly f → Poly (fun x => a * f x)

variable {f g : Config n → ℝ}

theorem Poly.cont (h : Poly f) : Continuous f := by
  induction h with
  | basic u => exact (smooth u).continuous
  | add _ _ a b => exact a.add b
  | scale _ _ b => exact continuous_const.mul b

theorem Poly.const (a : ℝ) : Poly (fun _ : Config n => a) := by
  simpa [mono] using Poly.scale a (Poly.basic (fun i : Empty => (i.elim : Index n)))

theorem Poly.coordinate (i : Index n) : Poly (coord i) := by
  have e : (coord i : Config n → ℝ) = mono (fun _ : Unit => i) :=
    funext fun x => (Fintype.prod_unique (fun _ : Unit => coord i x)).symm
  rw [e]
  exact .basic _

theorem Poly.times {I : Type} [Fintype I] (h : Poly f) (v : I → Index n) :
    Poly (f * mono v) := by
  induction h with
  | basic u =>
    have e : mono u * mono v = mono (Sum.elim u v) := by
      funext x
      simp [mono, Fintype.prod_sum_type]
    rw [e]
    exact .basic _
  | add _ _ a b => rw [add_mul]; exact a.add b
  | scale a _ b => simpa only [Pi.mul_def, mul_assoc] using (Poly.scale a b)

theorem Poly.mul (a : Poly f) (b : Poly g) : Poly (f*g) := by
  induction b with
  | basic v => exact a.times v
  | add _ _ p q => rw [mul_add]; exact p.add q
  | scale r _ h =>
    simpa only [Pi.mul_def, mul_left_comm (f _)] using Poly.scale r h

def restricted (s : Set (Config n)) : Subalgebra ℝ C(s,ℝ) where
  carrier := {u : C(s,ℝ) | ∃ p : Config n → ℝ, Poly p ∧ ∀ x : s, u x = p x.val}
  add_mem' := by
    rintro f g ⟨p,a,e⟩ ⟨q,b,d⟩
    exact ⟨_,a.add b,fun x => congrArg₂ (· + ·) (e x) (d x)⟩
  mul_mem' := by
    rintro f g ⟨p,a,e⟩ ⟨q,b,d⟩
    exact ⟨_,a.mul b,fun x => congrArg₂ (· * ·) (e x) (d x)⟩
  algebraMap_mem' a := ⟨_,Poly.const a,fun _ => rfl⟩

theorem separates (s : Set (Config n)) : (restricted s).SeparatesPoints := by
  intro x y ne
  by_contra! h
  apply ne
  apply Subtype.ext
  funext i
  apply PiLp.ext
  intro j
  let u : C(s,ℝ) := ⟨fun x => coord (i,j) x.val,(coord (i,j)).continuous.comp continuous_subtype_val⟩
  exact h u ⟨u,⟨_,Poly.coordinate (i,j),fun _ => rfl⟩,rfl⟩

theorem approx {s : Set (Config n)} (b : IsCompact s) (d : Continuous f) {ε : ℝ} (h : 0 < ε) :
    ∃ p, Poly p ∧ ∀ x ∈ s, ‖p x - f x‖ < ε := by
  let _ := isCompact_iff_compactSpace.mp b
  obtain ⟨g,e⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    _ (separates s) _ (d.comp continuous_subtype_val) ε h
  obtain ⟨p,a,z⟩ := g.property
  refine ⟨p,a,fun x hx => ?_⟩
  rw [← z ⟨x,hx⟩]
  exact e ⟨x,hx⟩

end KacLandau.MaxwellMolecules
end
