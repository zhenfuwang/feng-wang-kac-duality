import KacLandau.Forward
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The bounded weak Cauchy problem

Compactly supported C² spatial tests are used, with time-continuous pairings.
The generator acts on the test. A density and any a.e. equal representative
describe the same solution. The uniqueness assumption concerns this initial
datum only.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KacLandau

theorem PDF.same {X : Type*} [MeasureSpace X] {p q : PDF X} (e : p.prob = q.prob) :
    ∀ᵐ x, p x = q x := by
  have b := ((withDensity_eq_iff p.meas.ennreal_ofReal.aemeasurable
    q.meas.ennreal_ofReal.aemeasurable
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ p.nonneg)).mp p.int.2).ne).mp e)
  exact b.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (p.nonneg x) (q.nonneg x)).mp hx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]

abbrev Generator (X : Type*) := (X → ℝ) → X → ℝ

structure BoundedWeak (L : Generator X) (T : ℝ) (P : PDF X) (F : ℝ → PDF X) : Prop where
  initial : (F 0).prob = P.prob
  bounded : ∃ A : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x, F t x ≤ A
  equation : ∀ φ : X → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ContinuousOn (fun t => ∫ x, φ x ∂(F t).prob) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, Integrable (L φ) (F t).prob ∧
      HasDerivAt (fun s => ∫ x, φ x ∂(F s).prob) (∫ x, L φ x ∂(F t).prob) t

structure UniqueWeak (L : Generator X) (T : ℝ) (P : PDF X) (F : ℝ → PDF X)
    : Prop extends BoundedWeak L T P F where
  unique : ∀ G : ℝ → PDF X, BoundedWeak L T P G →
    ∀ t ∈ Icc 0 T, (G t).prob = (F t).prob

namespace Scheme

variable [BorelSpace X] [FiniteDimensional ℝ X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {S : Scheme X} {L : Generator X} {T : ℝ} {P : PDF X} {C : ℝ}
  {a : Start P C} {h : S.Reversible} {F : ℝ → PDF X}

def Consistent (S : Scheme X) (L : Generator X) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → S.Valid φ (L φ)

theorem Consistent.dense (c : S.Consistent L) : S.Dense := by
  intro f i ε he
  obtain ⟨g,k,d,e⟩ := lOne_approx i he
  exact ⟨g,L g,c g (d.of_le (by norm_cast)) k,e⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [FiniteDimensional ℝ X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)] in
theorem Limit.initial (l : Limit a h 0 (F 0)) : (F 0).prob = P.prob := by
  have m := mp_of_test (μ := (F 0).prob) (ν := P.prob) measurable_id fun w => by
    simp only [id_eq]
    rw [← l.dual, S.zero P.int,P.expect]
    rfl
  simpa using m.map_eq

theorem Consistent.weak (c : S.Consistent L) (l : ∀ t, Limit a h t (F t)) :
    BoundedWeak L T P F := by
  refine ⟨(l 0).initial,⟨C,fun t _ => ae_of_all _ (l t).cap⟩,?_⟩
  intro φ d k
  have v := c φ d k
  have e : (fun t => ∫ x, φ x ∂(F t).prob) = fun t => C * S.value φ a.test t :=
    funext fun t => (l t).forward v.int
  rw [e]
  refine ⟨((c.dense.cont v.int a.test).mono Icc_subset_Ici_self).const_mul _,?_⟩
  intro t ht
  obtain ⟨b⟩ := Start.exists_of_cap (P := F t) a.pos (ae_of_all _ (l t).cap)
  rw [(l t).forward v.int']
  exact ⟨b.expect_int v.int',(c.dense.deriv v a.test ht.1).const_mul C⟩

theorem Consistent.identify (c : S.Consistent L) (a : Start P C) (h : S.Reversible)
    (D : Exhaust X) (inv : ∀ m i, S.move m (Test.ofSet (D.meas i)) = Test.ofSet (D.meas i))
    (q : UniqueWeak L T P F) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ᵐ x, F t x ≤ C) ∧
    (∀ w : Test X, S.value P.val w t = ∫ x, w x ∂(F t).prob) ∧
    ∀ w : Test X, (∀ m, S.move m w = w) → (∫ x, w x ∂(F t).prob) = ∫ x, w x ∂P.prob := by
  choose G l using a.exists_limit h D inv
  have e := q.unique G (c.weak l) t ht
  refine ⟨(PDF.same e.symm).mono fun x hx => hx.le.trans ((l t).cap x),?_⟩
  rw [← e]
  exact ⟨(l t).dual,(l t).inv⟩

end Scheme
end KacLandau
end
