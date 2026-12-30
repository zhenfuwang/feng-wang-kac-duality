import KacLandau.ParabolicPath
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Exact propagation of the Gaussian barriers by the viscous walk

The moving Gaussian is an admissible test in the limiting duality identity.
The positive discrete walk preserves order, so the propagated upper and lower
bounds apply to a single weak solution even for nonsmooth initial data.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
open Heat

variable {n : ℕ} {d t ε γ T M : ℝ} {χ : ℝ → ℝ}

theorem zero_width (ε : ℝ) (n : ℕ) : spread ε n 0 = (Heat.law n).val := by
  ext x
  simp [spread,width,law_eq]

theorem propagate_profile (p : 0 < ε) (cut : Profile χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (ht : 0 ≤ T) (w : Test (Config n)) :
    (walk_profile γ p cut n).value (Heat.law n).val w T = pair (spread ε n T) w := by
  let S := walk_profile γ p cut n
  have r := (consistent_profile γ p cut n lo hi).dense
  have i := spread_int p n
  rcases ht.eq_or_lt with h|h
  · subst T
    rw [zero_width,S.zero (Heat.law _).int]
  let v := S.backward T (spread ε n) w
  have d (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt v 0 s := by
    have b : S.Valid (spread ε n s) (flux ε n s) :=
      kernel_valid_profile γ p cut n (width_pos p s)
    have u := r.backward_deriv w i hs.2 b.int' (spread_l1_deriv p n hs) b
    rwa [S.sub b.int' b.int',sub_self] at u
  obtain ⟨s,_,e⟩ := exists_hasDerivAt_eq_slope v (fun _ => 0) h
    (r.backward_cont w i (spread_l1 p n T)) d
  rw [sub_zero,eq_div_iff h.ne',zero_mul] at e
  have q := sub_eq_zero.mp e.symm
  unfold v Scheme.backward at q
  rw [sub_self,sub_zero,zero_width,S.zero (i T)] at q
  exact q.symm

theorem pair_order {f g : Config n → ℝ} (i : Integrable f) (j : Integrable g)
    (h : ∀ w, pair f w ≤ pair g w) : ∀ᵐ x, f x ≤ g x := by
  apply ae_le_of_forall_setIntegral_le i j
  intro s m _
  have eq (u : Config n → ℝ) : pair u (Test.ofSet m) = ∫ x in s, u x := by
    rw [← integral_indicator m,pair]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s <;> simp [Test.ofSet,hx]
  simpa only [eq] using h (Test.ofSet m)

theorem value_order {S : Scheme (Config n)} {f g : Config n → ℝ}
    (i : Integrable f) (j : Integrable g) (h : ∀ᵐ x, f x ≤ g x)
    (w : Test (Config n)) (s : ℝ) : S.value f w s ≤ S.value g w s := by
  refine le_of_tendsto_of_tendsto' (S.limit i w s) (S.limit j w s) fun k => ?_
  let v := S.atTime k s w
  exact integral_mono_ae (v.mul i) (v.mul j)
    (h.mono fun x hx => mul_le_mul_of_nonneg_right hx (v.nonneg x))

theorem sandwich_profile (p : 0 < ε) (cut : Profile χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {P F : PDF (Config n)} {a : Scheme.Start P M} {c A : ℝ}
    (b : ∀ᵐ x, c * Heat.law n x ≤ P x ∧ P x ≤ A * Heat.law n x)
    (ht : 0 ≤ t) (l : Scheme.Limit a (reversible_profile γ p cut n) t F) :
    ∀ᵐ x, c * spread ε n t x ≤ F x ∧ F x ≤ A * spread ε n t x := by
  let S := walk_profile γ p cut n
  have z := (Heat.law n).int
  have r := spread_int p n t
  have u (w : Test (Config n)) : S.value P.val w t = pair F.val w :=
    (l.dual w).trans (F.expect w.val)
  have low : ∀ᵐ x, (c • spread ε n t) x ≤ F x := by
    refine pair_order (r.smul c) F.int fun w => ?_
    have k := value_order (S := S) (z.smul c) P.int (b.mono fun _ e => e.1) w t
    rwa [pair_mul,← u,← propagate_profile p cut lo hi ht,← S.smul z]
  have high : ∀ᵐ x, F x ≤ (A • spread ε n t) x := by
    refine pair_order F.int (r.smul A) fun w => ?_
    have k := value_order (S := S) P.int (z.smul A) (b.mono fun _ e => e.2) w t
    rwa [pair_mul,← u,← propagate_profile p cut lo hi ht,← S.smul z]
  exact low.and high

theorem sandwich (p : 0 < ε) (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {P F : PDF (Config n)} {a : Scheme.Start P M} {c A : ℝ}
    (b : ∀ᵐ x, c * Heat.law n x ≤ P x ∧ P x ≤ A * Heat.law n x)
    (ht : 0 ≤ t) (l : Scheme.Limit a (reversible γ p cut n) t F) :
    ∀ᵐ x, c * spread ε n t x ≤ F x ∧ F x ≤ A * spread ε n t x :=
  sandwich_profile p (cut : Profile χ) lo hi b ht l

theorem propagate (p : 0 < ε) (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (ht : 0 ≤ T) (w : Test (Config n)) :
    (walk γ p cut n).value (Heat.law n).val w T = pair (spread ε n T) w :=
  propagate_profile p (cut : Profile χ) lo hi ht w

end KacLandau.Barrier.ViscousWalk
end
