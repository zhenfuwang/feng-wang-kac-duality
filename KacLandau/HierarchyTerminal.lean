import KacLandau.Correlations

/-!
# Lemma 4.4. Exact final data of the correlations

Compute the weighted marginal of each monomial of the terminal U-statistic.
The alternating sum annihilates a monomial unless it contains the entire
active set. In the surviving monomials each active factor is centered.
Counting supersets gives the ratio of binomial coefficients.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy
open Cluster Duality

variable {N k : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {φ : Velocity → ℝ}

private def frozenProduct (c : ℝ) (u : Fin N → ℝ) (q s : Finset (Fin N)) :=
  ∏ i ∈ q, if i ∈ s then u i else c

private theorem project_monomial (h : Integrable φ μ)
    (q s : Finset (Fin N)) (x : Config N) :
    Integrable (fun y => ∏ i ∈ q, φ (splice s x y i)) (law N μ) ∧
      (∫ y, ∏ i ∈ q, φ (splice s x y i) ∂law N μ) =
        frozenProduct (∫ v, φ v ∂μ) (fun i => φ (x i)) q s := by
  let g (i : Fin N) (v : Velocity) := if i ∈ q then φ (if i ∈ s then x i else v) else 1
  have e (y : Config N) : (∏ i ∈ q, φ (splice s x y i)) = ∏ i, g i (y i) := by
    unfold g splice
    exact (prod_ite_mem_eq q _).symm
  have j (i) : Integrable (g i) μ := by
    by_cases a : i ∈ q
    · by_cases b : i ∈ s
      · simpa only [g,a,b,↓reduceIte] using integrable_const (μ := μ) (φ (x i))
      · simpa only [g,a,b,↓reduceIte] using h
    simpa only [g,a,↓reduceIte] using integrable_const (μ := μ) (1:ℝ)
  simp_rw [e]
  refine ⟨Integrable.fintype_prod (μ := fun _ => μ) j,?_⟩
  rw [integral_fintype_prod_eq_prod (μ := fun _ => μ) g, frozenProduct, ← prod_ite_mem_eq q]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i ∈ q <;> by_cases b : i ∈ s <;> simp [g,a,b]

/-- Projection onto an arbitrary set of labels, before inclusion–exclusion. -/
theorem marginal_terminal (h : Integrable φ μ) (k : ℕ) (s : Finset (Fin N)) (x : Config N) :
    marginal μ (terminal k φ) s x =
      (∑ q ∈ (univ : Finset (Fin N)).powersetCard k,
        ∏ i ∈ q, if i ∈ s then φ (x i) else ∫ v, φ v ∂μ) / (N.choose k : ℝ) := by
  unfold marginal terminal
  rw [integral_div,integral_finsetSum _ fun q _ => (project_monomial h q s x).1]
  exact congrArg (· / (N.choose k : ℝ)) (sum_congr rfl fun q _ =>
    (project_monomial h q s x).2)

private theorem frozen_avoid (c : ℝ) (u : Fin N → ℝ) {q : Finset (Fin N)} {i : Fin N}
    (h : i ∉ q) (s : Finset (Fin N)) :
    frozenProduct c u q (insert i s) = frozenProduct c u q s := by
  refine prod_congr rfl fun j hj => ?_
  have e : j ≠ i := fun e => h (e ▸ hj)
  simp [e]

private theorem frozen_contrast (c : ℝ) (u : Fin N → ℝ) (q s : Finset (Fin N)) :
    contrast (frozenProduct c u q) s =
      if s ⊆ q then c^(q.card-s.card) * ∏ i ∈ s, (u i - c) else 0 := by
  induction s using Finset.induction_on generalizing q with
  | empty => simp [contrast,frozenProduct]
  | @insert i s hi ih =>
    rw [contrast_insert _ hi]
    by_cases h : i ∈ q
    · have a (t : Finset (Fin N)) : frozenProduct c u q (insert i t) =
          u i * frozenProduct c u (q.erase i) t := by
        rw [← frozen_avoid c u (notMem_erase i q) t]
        unfold frozenProduct
        rw [← mul_prod_erase _ _ h, ite_eq_left (mem_insert_self ..)]
      have b (t) (ht : t ∈ s.powerset) : frozenProduct c u q t =
          c * frozenProduct c u (q.erase i) t := by
        unfold frozenProduct
        rw [← mul_prod_erase _ _ h,ite_eq_right (notMem_of_mem_powerset_of_notMem ht hi)]
      have e : contrast (fun t => frozenProduct c u q (insert i t)) s -
          contrast (frozenProduct c u q) s =
          (u i - c) * contrast (frozenProduct c u (q.erase i)) s := by
        unfold contrast
        rw [← sum_sub_distrib,mul_sum]
        exact sum_congr rfl fun t ht => by simp only [a,b t ht]; ring
      rw [e,ih,card_erase_of_mem h,card_insert_of_notMem hi,prod_insert hi]
      simp only [subset_erase,hi,not_false_eq_true,and_true,insert_subset_iff,h,true_and]
      by_cases d : s ⊆ q
      · simp only [d,↓reduceIte,show q.card - 1 - s.card = q.card - (s.card + 1) by omega]
        ring
      simp [d]
    simp only [frozen_avoid c u h,sub_self,insert_subset_iff,h,false_and,↓reduceIte]

/-- The number of k-subsets containing a given active set. -/
theorem containing_card (s : Finset (Fin N)) (hs : s.card ≤ k) :
    (((univ : Finset (Fin N)).powersetCard k).filter (fun q => s ⊆ q)).card =
      (N - s.card).choose (k - s.card) := by
  have d (r : Finset (Fin N)) (hr : r ∈ (univ \ s).powersetCard (k-s.card)) :
      Disjoint s r := disjoint_left.mpr fun _ hi h => (mem_sdiff.mp
        ((mem_powersetCard.mp hr).1 h)).2 hi
  have z : ((univ \ s).powersetCard (k-s.card)).card = (N-s.card).choose (k-s.card) := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [← z]
  refine card_bij' (fun q _ => q \ s) (fun r _ => s ∪ r) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h,a⟩ := mem_filter.mp hq
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),by
      rw [card_sdiff_of_subset a,(mem_powersetCard.mp h).2]⟩
  · intro r hr
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint (d r hr),(mem_powersetCard.mp hr).2,Nat.add_sub_of_le hs]⟩,
      subset_union_left⟩
  · exact fun _ hq => union_sdiff_of_subset (mem_filter.mp hq).2
  exact fun r hr => union_sdiff_cancel_left (d r hr)

/-- Finite-N expression of Lemma 4.4 in factored form, including the
zero level and the identically vanishing levels above k. -/
theorem cumulant_terminal (h : Integrable φ μ) (hk : k ≤ N)
    (s : Finset (Fin N)) (x : Config N) :
    cumulant μ (terminal k φ) s x =
      (k.choose s.card : ℝ) / (N.choose s.card : ℝ) *
        ((∫ v, φ v ∂μ) ^ (k-s.card) * ∏ i ∈ s, (φ (x i) - ∫ v, φ v ∂μ)) := by
  let Q := (univ : Finset (Fin N)).powersetCard k
  let c := ∫ v, φ v ∂μ
  let u (i : Fin N) := φ (x i)
  let R := c^(k-s.card) * ∏ i ∈ s, (u i - c)
  have e : cumulant μ (terminal k φ) s x =
      (∑ q ∈ Q, contrast (frozenProduct c u q) s) / (N.choose k : ℝ) := by
    simp only [cumulant,contrast,marginal_terminal h,← mul_div_assoc,
      ← sum_div, mul_sum]
    rw [sum_comm]
    rfl
  have f : (∑ q ∈ Q, contrast (frozenProduct c u q) s) =
      (Q.filter (fun q => s ⊆ q)).card * R := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun q hq => ?_
    rw [frozen_contrast,(mem_powersetCard.mp hq).2]
  rw [e,f]
  by_cases hs : s.card ≤ k
  · have v : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have w : 0 < (N.choose s.card : ℝ) := by exact_mod_cast Nat.choose_pos (hs.trans hk)
    have p : (N.choose k : ℝ) * k.choose s.card =
        (N.choose s.card : ℝ) * (N-s.card).choose (k-s.card) := by
      exact_mod_cast Nat.choose_mul (n := N) hs
    unfold Q
    rw [containing_card s hs]
    change _ = _ * R
    field_simp
    linarith only [congrArg (· * R) p]
  have z : Q.filter (fun q => s ⊆ q) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp hq
    exact hs ((card_le_card b).trans_eq (mem_powersetCard.mp a).2)
  simp [z,Nat.choose_eq_zero_of_lt (not_le.mp hs)]

end KacLandau.Hierarchy
end
