import KacLandau.SystemLimit
import Mathlib.Data.Finset.Sort

/-!
# The terminal observable in Feng–Wang, §2.1

Average the product of a signed test over all k-element subsets of the
N labels. Exchangeability identifies this average with the actual marginal.
The backward evolution acts on [0,1]-valued tests. We translate and rescale
the terminal observable and undo the scale in the duality formula.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ContDiff
namespace KacLandau
namespace Duality

variable {k n : ℕ} {φ : Velocity → ℝ} {B : ℝ}

/-- The signed terminal value of Φ_N. -/
def terminal (k : ℕ) (φ : Velocity → ℝ) (x : Config n) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, φ (x i)) /
    (n.choose k : ℝ)

theorem measurable_terminal (d : Continuous φ) (k n : ℕ) :
    Measurable (terminal (n := n) k φ) :=
  (Finset.measurable_fun_sum _ fun _ _ =>
    Finset.measurable_fun_prod _ fun i _ => d.measurable.comp (measurable_pi_apply i)).div_const _

theorem terminal_bound (hn : k ≤ n) (b : ∀ v, |φ v| ≤ B) (x : Config n) :
    |terminal k φ x| ≤ B ^ k := by
  have p : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [terminal, abs_div, abs_of_pos p, div_le_iff₀ p]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (s : Finset (Fin n)) (hs : s ∈ Finset.univ.powersetCard k) :
      |∏ i ∈ s, φ (x i)| ≤ B ^ k := by
    rw [abs_prod]
    refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => b (x i))).trans_eq ?_
    rw [prod_const, (mem_powersetCard.mp hs).2]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem terminal_expect {μ : Measure (Config n)} [IsProbabilityMeasure μ]
    {ν : Measure (Config k)} [IsProbabilityMeasure ν] (hn : k ≤ n)
    (mp : ∀ e : Fin k ↪o Fin n, MeasurePreserving (fun x => x ∘ e) μ ν)
    (d : Continuous φ) (b : ∀ v, |φ v| ≤ B) :
    (∫ x, terminal k φ x ∂μ) = ∫ y, ∏ i, φ (y i) ∂ν := by
  let g (y : Config k) := ∏ i, φ (y i)
  have gi : Integrable g ν := by
    have gm : Measurable g := Finset.measurable_fun_prod _ fun i _ =>
      d.measurable.comp (measurable_pi_apply i)
    refine (integrable_const (B ^ k)).mono' gm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, show g y = ∏ i, φ (y i) from rfl, abs_prod]
    simpa using prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (φ (y i)))
      (fun i _ => b (y i))
  let a (s : Finset (Fin n)) (x : Config n) := ∏ i ∈ s, φ (x i)
  have leg (s : Finset (Fin n)) (hs : s ∈ Finset.univ.powersetCard k) :
      Integrable (a s) μ ∧ (∫ x, a s x ∂μ) = ∫ y, g y ∂ν := by
    have h := (mem_powersetCard.mp hs).2
    have eq : a s = fun x => g (x ∘ s.orderEmbOfFin h) := by
      funext x
      unfold a g
      exact (congrArg (fun r : Finset (Fin n) => ∏ i ∈ r, φ (x i))
        (s.map_orderEmbOfFin_univ h).symm).trans (Finset.prod_map ..)
    rw [eq]
    exact ⟨(mp _).integrable_comp_of_integrable gi, mp_int (mp _) gi⟩
  have p : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold terminal
  rw [integral_div, integral_finsetSum (f := a) _ fun s hs => (leg s hs).1,
    sum_congr rfl (fun s hs => (leg s hs).2), sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ p.ne']

def terminalTest (hn : k ≤ n) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    Test (Config n) where
  val x := (terminal k φ x + B^k) / (2 * B^k)
  meas := ((measurable_terminal d k n).add_const _).div_const _
  bound x := by
    have l := abs_le.mp (terminal_bound hn b x)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem test_expect (hn : k ≤ n) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B)
    (μ : Measure (Config n)) [IsProbabilityMeasure μ] :
    (∫ x, terminalTest hn d p b x ∂μ) =
      ((∫ x, terminal k φ x ∂μ) + B^k) / (2 * B^k) := by
  have i : Integrable (terminal (n := n) k φ) μ :=
    (integrable_const (B^k)).mono' (measurable_terminal d k n).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact terminal_bound hn b x)
  simp only [terminalTest, integral_div, integral_add i (integrable_const _),
    integral_const, probReal_univ, one_smul]

end Duality
end KacLandau
end
