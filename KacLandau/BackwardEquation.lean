import KacLandau.Master

/-!
# The weak backward equation of Feng–Wang, §2.1

The collision scheme determines a functional on L¹ at each time. Any
bounded representative of these functionals solves the backward equation
against compactly supported C² tests. The test acts on the whole velocity
configuration and the integrals below use Lebesgue measure.
-/

noncomputable section
open MeasureTheory Set
namespace KacLandau

/-- A backward observable with terminal test w representing the same
collision limit on every integrable density, including signed densities. -/
def Represents {n : ℕ} (γ T : ℝ) (w : Test (Config n))
    (Φ : ℝ → Test (Config n)) : Prop :=
  ∀ t, ∀ g : Config n → ℝ, Integrable g →
    (collisions γ n).value g w (T-t) = pair g (Φ t)

variable {n : ℕ} {γ T : ℝ} {w : Test (Config n)} {Φ : ℝ → Test (Config n)}

/-- Testing consistency with the constant one gives zero integral for
the master generator, with no boundary term at the collision diagonal. -/
theorem integral_landauMaster (a : -3 ≤ γ) (b : γ ≤ 1)
    (ψ : Config n → ℝ) (d : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ) :
    (∫ x, landauMaster γ n ψ x) = 0 := by
  have v := master_consistent a b n ψ d c
  by_contra h
  have p := abs_pos.mpr h
  obtain ⟨m,k⟩ := (v.consistent _ (half_pos p)).exists
  have q := k (Test.one (Config n))
  rw [(collision_reversible γ n).one m,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_pos ((collisions γ n).pos m)] at q
  have e := (mul_le_mul_iff_right₀ ((collisions γ n).pos m)).mp q
  simp only [pair,Test.one_apply,mul_one] at e
  exact (not_le.mpr (half_lt_self p)) e

namespace Represents

/-- Weak continuity up to the terminal time holds for every L¹ test. -/
theorem continuous (h : Represents γ T w Φ) (a : -3 ≤ γ) (b : γ ≤ 1)
    {g : Config n → ℝ} (i : Integrable g) :
    ContinuousOn (fun t => pair g (Φ t)) (Iic T) := by
  have j := (master_consistent a b n).dense.cont i w
  have u : ContinuousOn (fun t : ℝ => T-t) (Iic T) :=
    (continuous_const.sub continuous_id).continuousOn
  exact (j.comp u (fun _ ht => mem_Ici.mpr (sub_nonneg.mpr (mem_Iic.mp ht)))).congr (fun t _ => (h t g i).symm)

/-- The terminal condition and the backward Kolmogorov equation. -/
theorem weak (h : Represents γ T w Φ) (a : -3 ≤ γ) (b : γ ≤ 1)
    (ψ : Config n → ℝ) (d : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ) :
    (∫ x, ψ x * Φ T x) = (∫ x, ψ x * w x) ∧
    ContinuousOn (fun t => ∫ x, ψ x * Φ t x) (Iic T) ∧
    ∀ t < T, HasDerivAt (fun s => ∫ x, ψ x * Φ s x)
      (-(∫ x, landauMaster γ n ψ x * Φ t x)) t := by
  have v := master_consistent a b n ψ d c
  refine ⟨?_,h.continuous a b v.int,fun t ht => ?_⟩
  · change pair ψ (Φ T) = pair ψ w
    rw [← h T ψ v.int,sub_self,Scheme.zero _ v.int]
  have k := ((master_consistent a b n).dense.deriv v w (sub_pos.mpr ht)).comp t
    ((hasDerivAt_id' t).const_sub T)
  have e : (collisions γ n).value ψ w ∘ (fun s => T-s) = fun s => pair ψ (Φ s) :=
    funext fun s => h s ψ v.int
  rw [e,mul_neg_one,h t _ v.int'] at k
  exact k

theorem signed_pair (C : ℝ) (v : Test (Config n)) {g : Config n → ℝ} (i : Integrable g) :
    (∫ x, g x * (2 * C * v x - C)) =
      2 * C * (∫ x, g x * v x) - C * (∫ x, g x) := by
  have e (x) : g x * (2 * C * v x - C) = 2 * C * (g x * v x) - C * g x := by ring
  simp only [e,integral_sub ((v.mul i).const_mul _) (i.const_mul _),integral_const_mul]

/-- Undo the affine normalization of a signed terminal observable. -/
theorem signed_weak (h : Represents γ T w Φ) (a : -3 ≤ γ) (b : γ ≤ 1)
    (C : ℝ) (ψ : Config n → ℝ) (d : ContDiff ℝ 2 ψ) (c : HasCompactSupport ψ) :
    (∫ x, ψ x * (2 * C * Φ T x - C)) = (∫ x, ψ x * (2 * C * w x - C)) ∧
    ContinuousOn (fun t => ∫ x, ψ x * (2 * C * Φ t x - C)) (Iic T) ∧
    ∀ t < T, HasDerivAt (fun s => ∫ x, ψ x * (2 * C * Φ s x - C))
      (-(∫ x, landauMaster γ n ψ x * (2 * C * Φ t x - C))) t := by
  obtain ⟨e,k,r⟩ := h.weak a b ψ d c
  have v := master_consistent a b n ψ d c
  simp only [signed_pair C _ v.int,signed_pair C _ v.int',integral_landauMaster a b ψ d c,
    mul_zero,sub_zero]
  refine ⟨by rw [e],(k.const_mul _).sub continuousOn_const,fun t ht => ?_⟩
  simpa only [mul_neg] using ((r t ht).const_mul (2 * C)).sub_const (C * ∫ x, ψ x)

end Represents
end KacLandau
end
