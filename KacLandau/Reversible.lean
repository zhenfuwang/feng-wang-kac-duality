import KacLandau.Moving
import KacLandau.Density

/-! # Reversibility and the forward densities -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasureSpace X]

def Test.one (X : Type*) [MeasurableSpace X] : Test X := ⟨fun _ => 1,measurable_const,
  fun _ => ⟨zero_le_one,le_rfl⟩⟩

@[simp] theorem Test.one_apply (x : X) : Test.one X x = 1 := rfl

theorem PDF.as_test (P : PDF X) {C : ℝ} (hc : 0 < C) (cap : ∀ᵐ x, P x ≤ C) :
    ∃ v : Test X, Integrable v.val ∧ (∀ᵐ x, P x = C * v x) := by
  let v : Test X := ⟨fun x => min 1 (P x / C),measurable_const.min (P.meas.div_const C),
    fun x => ⟨le_min zero_le_one (div_nonneg (P.nonneg x) hc.le),min_le_left _ _⟩⟩
  have e : (fun x => P x / C) =ᵐ[volume] v.val :=
    cap.mono fun x hx => (min_eq_right ((div_le_one hc).mpr hx)).symm
  refine ⟨v,(P.int.div_const C).congr e,?_⟩
  filter_upwards [e] with x hx
  rw [← hx,mul_div_cancel₀ _ hc.ne']

namespace Scheme

structure Reversible (S : Scheme X) : Prop where
  int : ∀ m (v : Test X), Integrable v.val → Integrable (S.move m v).val
  rev : ∀ m (v w : Test X), Integrable v.val → pair (S.move m v).val w = pair v.val (S.move m w)
  one : ∀ m, S.move m (Test.one X) = Test.one X

variable {S : Scheme X} {v : Test X} {C : ℝ} {P : PDF X}

namespace Reversible

theorem walk_int (h : S.Reversible) (i : Integrable v.val) (m k : ℕ) :
    Integrable (S.atStep m k v).val := by
  induction k with
  | zero => exact i
  | succ k ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact h.int _ _ ih

theorem dual (h : S.Reversible) (i : Integrable v.val) (m k : ℕ) (w : Test X) :
    pair (S.atStep m k v).val w = pair v.val (S.atStep m k w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [atStep,Function.iterate_succ_apply']
    exact (h.rev m _ w (h.walk_int i m k)).trans (ih _)

theorem mass (h : S.Reversible) (i : Integrable v.val) (m k : ℕ) :
    ∫ x, S.atStep m k v x = ∫ x, v x := by
  have e := h.dual i m k (Test.one X)
  simpa only [pair,atStep,Function.iterate_fixed (h.one m),Test.one_apply,mul_one] using e

end Reversible

/-- A bounded initial density as a scaled test. This separates the choice of an
everywhere bounded representative from the a.e. cap on the input. -/
structure Start (P : PDF X) (C : ℝ) where
  test : Test X
  int : Integrable test.val
  eq : ∀ᵐ x, P x = C * test x
  pos : 0 < C

namespace Start

theorem exists_of_cap (hc : 0 < C) (cap : ∀ᵐ x, P x ≤ C) : Nonempty (Start P C) := by
  obtain ⟨v,i,e⟩ := P.as_test hc cap
  exact ⟨v,i,e,hc⟩

variable (a : Start P C)

theorem mass : C * ∫ x, a.test x = 1 := by
  rw [← integral_const_mul,← integral_congr_ae a.eq,P.mass]

def evolve (h : S.Reversible) (m : ℕ) (t : ℝ) : PDF X where
  val x := C * S.atTime m t a.test x
  meas := measurable_const.mul (S.atTime m t a.test).meas
  nonneg x := mul_nonneg a.pos.le ((S.atTime m t a.test).nonneg x)
  int := (h.walk_int a.int _ _).const_mul _
  mass := by rw [integral_const_mul,atTime,h.mass a.int,a.mass]

theorem cap (h : S.Reversible) (m : ℕ) (t : ℝ) (x : X) : a.evolve h m t x ≤ C :=
  mul_le_of_le_one_right a.pos.le ((S.atTime m t a.test).le_one x)

theorem dual (h : S.Reversible) (m : ℕ) (t : ℝ) (w : Test X) :
    pair (a.evolve h m t).val w = pair P.val (S.atTime m t w) := by
  change pair (C • (S.atTime m t a.test).val) w = _
  rw [pair_mul,atTime,h.dual a.int,← pair_mul]
  exact integral_congr_ae (a.eq.mono fun x hx => congrArg (· * S.atTime m t w x) hx.symm)

theorem invariant (h : S.Reversible) {w : Test X} (hw : ∀ m, S.move m w = w)
    (m : ℕ) (t : ℝ) :
    pair (a.evolve h m t).val w = pair P.val w := by
  rw [a.dual h,atTime,atStep,Function.iterate_fixed (hw _)]

theorem forward (S : Scheme X) (h : S.Reversible) (t : ℝ) {g : X → ℝ} (i : Integrable g) :
    Tendsto (fun m => ∫ x, a.evolve h m t x * g x) subnet
      (𝓝 (C * S.value g a.test t)) := by
  refine ((S.limit i a.test t).const_mul C).congr fun m => ?_
  rw [pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by
    change C * (g x * S.atTime m t a.test x) = C * S.atTime m t a.test x * g x
    ring)

end Start
end Scheme
end KacLandau
end
