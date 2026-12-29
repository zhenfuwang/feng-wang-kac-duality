import KacLandau.Strong
import KacLandau.Reversible
import KacLandau.Terminal

/-!
# Concentration of the terminal U-statistic

For a symmetric multiplier, every selection of k distinct labels gives the
same pairing. Average first over all k-subsets, then over disjoint blocks.
The second average has an absolute first moment at most ⌊N/k⌋^(-1/2).
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Duality

variable {n k : ℕ} {φ : Velocity → ℝ} {B : ℝ}

theorem terminal_symm (k : ℕ) (φ : Velocity → ℝ) (σ : Perm n) (x : Config n) :
    terminal k φ (x ∘ σ) = terminal k φ x := by
  unfold terminal
  congr 1
  have e := powersetCard_map σ.toEmbedding k Finset.univ
  rw [map_univ_equiv] at e
  conv => rhs; rw [e, sum_map]
  refine sum_congr rfl (fun s _ => ?_)
  exact (prod_map s σ.toEmbedding (fun i => φ (x i))).symm

def localTest (k : ℕ) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    Test (Config k) where
  val y := ((∏ i, φ (y i)) + B^k) / (2 * B^k)
  meas := ((Finset.measurable_fun_prod _ fun i _ =>
    d.measurable.comp (measurable_pi_apply i)).add_const _).div_const _
  bound y := by
    have j : |∏ i, φ (y i)| ≤ B^k := by
      rw [abs_prod]
      simpa using prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (φ (y i)))
        (fun i _ => b (y i))
    have l := abs_le.mp j
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- For n < k, choose a constant. No estimate on this finite prefix is used. -/
def observable (k : ℕ) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B)
    (n : ℕ) : Test (Config n) :=
  if hn : k ≤ n then terminalTest hn d p b else Test.one _

theorem observable_symm (k : ℕ) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B)
    (n : ℕ) (σ : Perm n) (x : Config n) :
    observable k d p b n (x ∘ σ) = observable k d p b n x := by
  unfold observable
  split
  · simp only [terminalTest, terminal_symm]
  · rfl

variable (μ : Measure Velocity) [IsProbabilityMeasure μ]

private theorem average_covariance {ι : Type} (s : Finset ι) (hs : 0 < s.card)
    (u : Test (Config k)) (v : Config n → ℝ) (m : Measurable v) (b : ∀ x, ‖v x‖ ≤ 1)
    (sym : ∀ (σ : Perm n) x, v (x ∘ σ) = v x)
    {e : Fin k → Fin n} (he : Function.Injective e)
    (a : ι → Config n → ℝ)
    (ha : ∀ i ∈ s, ∃ r : Fin k → Fin n, Function.Injective r ∧
      ∀ x, a i x = u.centered (law k μ) (x ∘ r)) :
    (∫ x, ((∑ i ∈ s, a i x) / (s.card : ℝ)) * v x ∂law n μ) =
      ∫ x, u.centered (law k μ) (x ∘ e) * v x ∂law n μ := by
  have ji (r : Fin k → Fin n) (hr : Function.Injective r) :
      Integrable (fun x => u.centered (law k μ) (x ∘ r) * v x) (law n μ) :=
    ((mp_block μ hr).integrable_comp_of_integrable (u.center_int _)).mul_bdd
      m.aestronglyMeasurable (ae_of_all _ b)
  have leg (i) (hi : i ∈ s) :
      Integrable (fun x => a i x * v x) (law n μ) ∧
      (∫ x, a i x * v x ∂law n μ) =
        ∫ x, u.centered (law k μ) (x ∘ e) * v x ∂law n μ := by
    obtain ⟨r,hr,h⟩ := ha i hi
    obtain ⟨σ,l⟩ := perm_extends he hr
    simp only [h]
    refine ⟨ji r hr, Eq.trans ?_ (mp_int (mp_block μ σ.injective) (ji e he))⟩
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have eq : (x ∘ σ) ∘ e = x ∘ r := by funext j; simp [l]
    simp only [eq, sym]
  simp only [div_mul_eq_mul_div, sum_mul]
  rw [integral_div, integral_finsetSum _ fun i hi => (leg i hi).1,
    sum_congr rfl (fun i hi => (leg i hi).2), sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]

theorem observable_variance (hk : 0 < k) (hn : k ≤ n) (d : Continuous φ)
    (p : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    (∫ x, (observable k d p b n x - ∫ y, localTest k d p b y ∂law k μ)^2 ∂law n μ) ≤
      √(1 / ((n/k:ℕ):ℝ)) := by
  let u := localTest k d p b
  let c := ∫ y, u y ∂law k μ
  let v := fun x => observable k d p b n x - c
  have m : Measurable v := (observable k d p b n).meas.sub measurable_const
  have l : 0 ≤ c := integral_nonneg u.nonneg
  have q : c ≤ 1 := by
    simpa [c] using integral_mono (u.integrable (law k μ)) (integrable_const (1:ℝ)) u.le_one
  have vb (x) : ‖v x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by unfold v; linarith [(observable k d p b n).nonneg x],
      by unfold v; linarith [(observable k d p b n).le_one x]⟩
  have vs (σ : Perm n) (x) : v (x ∘ σ) = v x := by
    unfold v
    rw [observable_symm]
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  let a (s : Finset (Fin n)) (x : Config n) :=
    ((∏ i ∈ s, φ (x i)) + B^k) / (2 * B^k) - c
  have card : S.card = n.choose k := by simp [S, card_powersetCard]
  have cs : 0 < S.card := card ▸ Nat.choose_pos hn
  have e (x) : (∑ s ∈ S, a s x) / (S.card : ℝ) = v x := by
    unfold a v observable
    rw [dite_eq_left hn, sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change _ = (((∑ s ∈ S, ∏ i ∈ s, φ (x i)) / (n.choose k : ℝ)) + B^k) / (2 * B^k) - c
    rw [← card]
    field_simp
  have hh := average_covariance μ S cs u v m vb vs (Fin.castLE_injective hn) a (by
    intro s hs
    have h := (mem_powersetCard.mp hs).2
    refine ⟨s.orderEmbOfFin h, (s.orderEmbOfFin h).injective, fun x => ?_⟩
    have w : (∏ i ∈ s, φ (x i)) = ∏ i, φ (x (s.orderEmbOfFin h i)) :=
      (congrArg (fun r : Finset (Fin n) => ∏ i ∈ r, φ (x i))
        (s.map_orderEmbOfFin_univ h).symm).trans (Finset.prod_map ..)
    unfold a
    rw [w]
    rfl)
  have dd := average_covariance μ (Finset.univ : Finset (Fin (n/k)))
    (by simpa using Nat.div_pos hn hk) u v m vb vs (Fin.castLE_injective hn)
    (fun i x => u.centered (law k μ) (x ∘ slot i))
    (fun i _ => ⟨slot i, slot_inj i, fun _ => rfl⟩)
  simp only [e] at hh
  simp only [card_univ, Fintype.card_fin] at dd
  change (∫ x, v x ^ 2 ∂law n μ) ≤ _
  simp only [sq]
  rw [hh, ← dd]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((blockTest μ u n).integrable _) ?_).trans (block_estimate μ u n)))
  refine ae_of_all _ fun x => ?_
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using vb x)

theorem variance_limit (hk : 0 < k) (d : Continuous φ) (p : 0 < B) (b : ∀ v, |φ v| ≤ B) :
    Tendsto (fun n => ∫ x, (observable k d p b n x -
      ∫ y, localTest k d p b y ∂law k μ)^2 ∂law n μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n/k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hk.ne')
  exact squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((eventually_ge_atTop k).mono fun _ hn => observable_variance μ hk hn d p b)
    (by simpa only [Real.sqrt_zero] using (h.const_div_atTop 1).sqrt)

end KacLandau.Duality
end
