import KacLandau.ParabolicSpaceInitial

/-! # Regularity of the classical viscous solution up to the initial time -/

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

structure Enhanced (γ ε : ℝ) (χ : ℝ → ℝ) (U : ℝ → Config n → ℝ) : Prop where
  classical : ∀ T, ClassicalSolution γ ε χ T U
  smooth : ∀ t ≥ 0, ContDiff ℝ ∞ (U t)
  rhs : ContinuousOn (fun z : ℝ × Config n => regularized γ ε χ n (U z.1) z.2) (Ici 0 ×ˢ univ)
  gradient : ∀ a, ContinuousOn (fun z : ℝ × Config n => dir a (U z.1) z.2) (Ici 0 ×ˢ univ)
  mixed : ∀ a, ContinuousOn
    (fun z : ℝ × Config n => dir a (regularized γ ε χ n (U z.1)) z.2) (Ioi 0 ×ˢ univ)
  differentiate : ∀ t > 0, ∀ x a,
    HasDerivAt (fun s => dir a (U s) x) (dir a (regularized γ ε χ n (U t)) x) t

theorem close_half {f : Z n → ℝ} (d : Continuous (fun x => f (0,x)))
    (e : ∀ x, Tendsto f (here x) (𝓝 (f (0,x))))
    (j : ∀ t > 0, ∀ x, ContinuousAt f (t,x)) :
    ContinuousOn f (Ici 0 ×ˢ univ) := by
  rintro ⟨t,x⟩ hx
  rcases (show 0 ≤ t from hx.1).eq_or_lt with ht|ht
  · subst t
    change Tendsto f (𝓝[Ici (0:ℝ) ×ˢ univ] (0,x)) (𝓝 (f (0,x)))
    rw [nhdsWithin_prod_eq,nhdsWithin_univ,show Ici (0:ℝ) = {0} ∪ Ioi 0 by
      ext; simp [eq_comm,le_iff_eq_or_lt],nhdsWithin_union,nhdsWithin_singleton,
      sup_prod,pure_prod,tendsto_sup,tendsto_map'_iff]
    exact ⟨d.tendsto _,e x⟩
  exact (j _ ht _).continuousWithinAt

theorem continuous_cap {R : PDF (Config n)} (d : Continuous u) (b : ∀ y, R y ≤ M)
    (e : u =ᵐ[volume] R.val) : ∀ x, |u x| ≤ M := by
  have a : (fun x => min |u x| M) = fun x => |u x| := by
    refine (Continuous.ae_eq_iff_eq volume (d.abs.min continuous_const) d.abs).mp ?_
    filter_upwards [e] with x hx
    exact min_eq_left (by rw [hx,abs_of_nonneg (R.nonneg x)]; exact b _)
  exact fun x => min_eq_left_iff.mp (congrFun a x)

end KacLandau.Parabolic.Interior
end
