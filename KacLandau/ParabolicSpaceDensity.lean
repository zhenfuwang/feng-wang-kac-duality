import KacLandau.ParabolicSpaceClassical
import KacLandau.ParabolicSpaceEquivariance
import KacLandau.ParabolicExistence

/-! # Smooth representatives of the limiting probability laws -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {W : ℕ → ℝ → Space (Config n)} {t M : ℝ} {F : ℝ → PDF (Config n)}
    {D : (Config n → ℝ) → Config n → ℝ}

variable {P : PDF (Config n)} {S : Scheme (Config n)} {s : Scheme.Start P M}
    {r : S.Reversible} {x : Config n}

theorem le_of_ae (d : Continuous u) (e : Continuous v) (a : ∀ᵐ x, u x ≤ v x) :
    ∀ x, u x ≤ v x := by
  have i : (fun x => min (u x) (v x)) = u := by
    refine (Continuous.ae_eq_iff_eq volume (d.min e) d).mp ?_
    exact a.mono fun _ hy => min_eq_left hy
  exact fun x => min_eq_left_iff.mp (congrFun i x)

theorem pdf_of_limit (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (dp : ContDiff ℝ ∞ P.val) (b : ∀ x, P x ≤ M)
    (d : S.Consistent (regularized γ ε χ n)) (l : ∀ t, Scheme.Limit s r t (F t)) :
    ∃ G : ℝ → PDF (Config n), Enhanced γ ε χ (fun t => (G t).val) ∧ G 0 = P ∧
      (∀ t, Scheme.Limit s r t (G t)) ∧ ∀ t, (G t).val =ᵐ[volume] (F t).val := by
  obtain ⟨U,h,e,a⟩ := enhanced_of_limit p c nn dp b d l
  have q (t : ℝ) : Continuous (U t) := (a t).1.continuous
  have i (t : ℝ) := (a t).2
  have y (t : ℝ) : ∀ x, 0 ≤ U t x := by
    refine le_of_ae continuous_const (q t) ?_
    filter_upwards [i t] with x hx
    exact ((F t).nonneg _).trans_eq hx.symm
  let G (t : ℝ) : PDF (Config n) :=
    ⟨U t,(q t).measurable,y t,(F t).int.congr (i t).symm,
      (integral_congr_ae (i t)).trans (F t).mass⟩
  refine ⟨G,h,?_,fun t => ViscousWalk.replace_limit (l t) (i t) ?_,i⟩
  · have inj : Function.Injective (@PDF.val (Config n) _) := by
      rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ e
      dsimp only at e
      cases e
      rfl
    exact inj e
  exact fun x => (le_abs_self _).trans (continuous_cap (q t) (l t).cap (i t) x)

/-- Any initial essential upper bound propagates pointwise. -/
theorem Enhanced.cap (h : Enhanced γ ε χ (fun t => (F t).val)) (p : 0 < ε)
    (cut : ViscousWalk.Profile χ) {D : ℝ} (b : ∀ᵐ x, F 0 x ≤ D)
    (t : ℝ) (ht : 0 ≤ t) (x : Config n) : F t x ≤ D := by
  have y : ClassicalSolution γ ε χ t (fun _ _ => D : ℝ → Config n → ℝ) := by
    refine ⟨continuousOn_const,⟨|D|,fun _ _ _ => le_rfl⟩,fun _ _ => contDiff_const,?_⟩
    intro s _ z
    rw [constant_zero]
    exact hasDerivAt_const _ _
  exact (h.classical t).comparison y p.le (fun r => (cut.range r).1)
    (le_of_ae (h.smooth 0 le_rfl).continuous continuous_const b) ⟨ht,le_rfl⟩ x

end KacLandau.Parabolic.Interior
end
