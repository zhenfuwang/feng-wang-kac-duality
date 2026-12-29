import KacLandau.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Choose.Cast

/-!
# Weighted marginals and the cluster expansion (Feng–Wang, §2.2)

Fix a time and a one-particle probability law μ. For a set of labels s,
`marginal μ Φ s` freezes the coordinates in s and integrates all others.
We keep all N coordinates as arguments, so that the summands in the
expansion are functions on the same product space. The unused coordinates
have unit mass. No symmetry is needed until the binomial bound (Lemma 2.4).
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.Cluster

variable {n : ℕ} {s t : Finset (Fin n)}

/-- The alternating sum defining a correlation from its marginals. -/
def contrast (M : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * M t

theorem contrast_insert (M : Finset (Fin n) → ℝ) {i : Fin n} (hi : i ∉ s) :
    contrast M (insert i s) = contrast (fun t => M (insert i t)) s - contrast M s := by
  unfold contrast
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have h := card_le_card (mem_powerset.mp ht)
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_of_mem_powerset_of_notMem ht hi),
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
  ring

theorem inversion (M : Finset (Fin n) → ℝ) (s : Finset (Fin n)) :
    ∑ t ∈ s.powerset, contrast M t = M s := by
  induction s using Finset.induction_on generalizing M with
  | empty => simp [contrast]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have d : ∑ t ∈ s.powerset, contrast M (insert i t) =
        ∑ t ∈ s.powerset, (contrast (fun r => M (insert i r)) t - contrast M t) :=
      sum_congr rfl fun _ ht => contrast_insert M (notMem_of_mem_powerset_of_notMem ht hi)
    rw [d, sum_sub_distrib, ih, ih]
    ring

variable {X : Type*}

/-- Keep s from the first configuration and resample its complement. -/
def splice (s : Finset (Fin n)) (x y : Fin n → X) (i : Fin n) :=
  if i ∈ s then x i else y i

variable [MeasurableSpace X] (μ : Measure X)

def marginal (Φ : (Fin n → X) → ℝ) (s : Finset (Fin n)) (x : Fin n → X) :=
  ∫ y, Φ (splice s x y) ∂law n μ

def cumulant (Φ : (Fin n → X) → ℝ) (s : Finset (Fin n)) (x : Fin n → X) :=
  contrast (fun t => marginal μ Φ t x) s

theorem expansion (Φ : (Fin n → X) → ℝ) (s : Finset (Fin n)) (x : Fin n → X) :
    ∑ t ∈ s.powerset, cumulant μ Φ t x = marginal μ Φ s x :=
  inversion (fun t => marginal μ Φ t x) s

theorem frozen (Φ : (Fin n → X) → ℝ) (s : Finset (Fin n)) (x y : Fin n → X) :
    cumulant μ Φ s (splice s x y) = cumulant μ Φ s x := by
  unfold cumulant contrast
  refine sum_congr rfl fun t ht => ?_
  have e (z : Fin n → X) : splice t (splice s x y) z = splice t x z := by
    funext i
    by_cases h : i ∈ t
    · simp [splice, h, mem_powerset.mp ht h]
    · simp [splice, h]
  simp only [marginal, e]

variable [IsProbabilityMeasure μ]

theorem full_expansion (Φ : (Fin n → X) → ℝ) (x : Fin n → X) :
    ∑ t ∈ univ.powerset, cumulant μ Φ t x = Φ x := by
  have e (y : Fin n → X) : splice univ x y = x := by funext i; simp [splice]
  rw [expansion]
  simp [marginal, e]

theorem mp_splice (s : Finset (Fin n)) :
    MeasurePreserving (fun z : (Fin n → X) × (Fin n → X) => splice s z.1 z.2)
      ((law n μ).prod (law n μ)) (law n μ) := by
  let p (i : Fin n) (z : X × X) := if i ∈ s then z.1 else z.2
  have a (i : Fin n) : MeasurePreserving (p i) (μ.prod μ) μ := by
    by_cases h : i ∈ s
    · simpa only [p, h, ↓reduceIte] using
        (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa only [p, h, ↓reduceIte] using
        (measurePreserving_snd (μ := μ) (ν := μ))
  exact (measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) a).comp (mp_zip μ)

omit [IsProbabilityMeasure μ] in
private theorem int_bound {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} {B : ℝ} (m : Measurable f) (b : ∀ x, |f x| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' m.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact b x)

variable {Φ : (Fin n → X) → ℝ} {B : ℝ}
  (m : Measurable Φ) (b : ∀ x, |Φ x| ≤ B)
include m

theorem marginal_meas (s : Finset (Fin n)) : Measurable (marginal μ Φ s) :=
  (m.comp (mp_splice μ s).measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem cumulant_meas (s : Finset (Fin n)) : Measurable (cumulant μ Φ s) :=
  measurable_fun_sum _ fun t _ => measurable_const.mul (marginal_meas μ m t)

section Restriction

variable {j : ℕ} [Nonempty (Fin j)] {e : Fin j → Fin n}

/-- Realize the correlation on its own j coordinates. Labels outside the
image of e can use any completion because of `frozen`. -/
def restricted (Φ : (Fin n → X) → ℝ) (e : Fin j → Fin n) (x : Fin j → X) :=
  cumulant μ Φ (univ.image e) (x ∘ Function.invFun e)

omit m [IsProbabilityMeasure μ] in
theorem restricted_comp (Φ : (Fin n → X) → ℝ) (he : Function.Injective e) (x : Fin n → X) :
    restricted μ Φ e (x ∘ e) = cumulant μ Φ (univ.image e) x := by
  let y := (x ∘ e) ∘ Function.invFun e
  have h : splice (univ.image e) y x = x := by
    funext i
    by_cases hi : i ∈ univ.image e
    · rw [splice, ite_eq_left hi]
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      simp only [y, Function.comp_apply, Function.leftInverse_invFun he l]
    rw [splice, ite_eq_right hi]
  exact (frozen μ Φ (univ.image e) y x).symm.trans (congrArg _ h)

theorem restricted_meas (e : Fin j → Fin n) : Measurable (restricted μ Φ e) := by
  have d : Measurable (fun x : Fin j → X => x ∘ Function.invFun e) :=
    Measurable.of_eval fun i => measurable_pi_apply (Function.invFun e i)
  exact (cumulant_meas μ m (univ.image e)).comp d

theorem restrict_norm (he : Function.Injective e) :
    (∫ x, restricted μ Φ e x ^ 2 ∂law j μ) =
      ∫ x, cumulant μ Φ (univ.image e) x ^ 2 ∂law n μ := by
  have p : Measurable (fun x => restricted μ Φ e x ^ 2) := (restricted_meas μ m e).pow_const 2
  rw [← int_mp (mp_block μ he) p]
  simp only [restricted_comp μ Φ he]

end Restriction

include b

theorem marginal_bound (s : Finset (Fin n)) (x : Fin n → X) :
    |marginal μ Φ s x| ≤ B := by
  have h : Measurable (fun y => Φ (splice s x y)) :=
    (m.comp (mp_splice μ s).measurable).comp measurable_prodMk_left
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (int_bound (ν := law n μ) h (fun y => b (splice s x y))).abs
    (integrable_const B) (fun y => b (splice s x y))

theorem cumulant_bound (s : Finset (Fin n)) (x : Fin n → X) :
    |cumulant μ Φ s x| ≤ s.powerset.card * B := by
  unfold cumulant contrast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t _ => ?_
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
    marginal_bound μ m b t x

/-- Resampling twice leaves precisely the intersection of the two frozen sets. -/
theorem tower (s t : Finset (Fin n)) (x : Fin n → X) :
    ∫ y, marginal μ Φ t (splice s x y) ∂law n μ = marginal μ Φ (s ∩ t) x := by
  have e (y z : Fin n → X) :
      splice t (splice s x y) z = splice (s ∩ t) x (splice t y z) := by
    funext i
    by_cases a : i ∈ s <;> by_cases c : i ∈ t <;> simp [splice, a, c]
  let g := fun y => Φ (splice (s ∩ t) x y)
  have h : Measurable g :=
    (m.comp (mp_splice μ (s ∩ t)).measurable).comp measurable_prodMk_left
  have j := int_bound (ν := law n μ) h (fun y => b (splice (s ∩ t) x y))
  have k := (mp_splice μ t).integrable_comp_of_integrable j
  have l := mp_int (mp_splice μ t) j
  simp only [Function.comp_def] at k
  rw [integral_prod _ k] at l
  simp only [marginal, e]
  exact l

theorem average_zero (ht : ¬ t ⊆ s) (x : Fin n → X) :
    ∫ y, cumulant μ Φ t (splice s x y) ∂law n μ = 0 := by
  let M := fun r => marginal μ Φ (s ∩ r) x
  have a (r : Finset (Fin n)) : Integrable (fun y => marginal μ Φ r (splice s x y)) (law n μ) :=
    int_bound ((marginal_meas μ m r).comp
      ((mp_splice μ s).measurable.comp measurable_prodMk_left))
      (fun _ => marginal_bound μ m b r _)
  have k : ∫ y, cumulant μ Φ t (splice s x y) ∂law n μ = contrast M t := by
    unfold cumulant contrast
    rw [integral_finsetSum _ fun r _ => (a r).const_mul _]
    refine sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, tower μ m b]
  rw [k]
  obtain ⟨i,hi,hs⟩ := Finset.not_subset.mp ht
  have eq : (fun r => M (insert i r)) = M := by
    funext r
    have j : s ∩ insert i r = s ∩ r := by
      ext u
      by_cases w : u = i
      · simp [w, hs]
      · simp [w]
    simp only [M, j]
  rw [← insert_erase hi, contrast_insert M (notMem_erase _ _), eq, sub_self]

/-- Zero expectation with respect to each individual active coordinate. -/
theorem centered {i : Fin n} (hi : i ∈ s) (x : Fin n → X) :
    ∫ v, cumulant μ Φ s (Function.update x i v) ∂μ = 0 := by
  have w : ¬ s ⊆ univ.erase i := fun h => notMem_erase i univ (h hi)
  have h (y : Fin n → X) : Function.update x i (y i) = splice (univ.erase i) x y := by
    funext j
    by_cases e : j = i
    · simp [e, splice]
    · simp [splice, e]
  have r : Measurable (fun v => cumulant μ Φ s (Function.update x i v)) :=
    (cumulant_meas μ m s).comp (measurable_update x)
  rw [← int_mp (mp_eval (ι := Fin n) μ i) r]
  simp only [h]
  exact average_zero μ m b w x

private theorem cross_int (s t : Finset (Fin n)) :
    Integrable (fun x => cumulant μ Φ s x * cumulant μ Φ t x) (law n μ) := by
  refine int_bound ((cumulant_meas μ m s).mul (cumulant_meas μ m t))
    (B := (s.powerset.card * B) * (t.powerset.card * B)) (fun x => ?_)
  rw [abs_mul]
  exact mul_le_mul (cumulant_bound μ m b s x) (cumulant_bound μ m b t x)
    (abs_nonneg _) ((abs_nonneg _).trans (cumulant_bound μ m b s x))

private theorem cross_zero (ht : ¬ t ⊆ s) :
    ∫ x, cumulant μ Φ s x * cumulant μ Φ t x ∂law n μ = 0 := by
  have j := cross_int μ m b s t
  have k := (mp_splice μ s).integrable_comp_of_integrable j
  simp only [Function.comp_def] at k
  rw [← mp_int (mp_splice μ s) j, integral_prod _ k]
  simp only [frozen, integral_const_mul, average_zero μ m b ht, mul_zero, integral_zero]

theorem orthogonal (h : s ≠ t) :
    ∫ x, cumulant μ Φ s x * cumulant μ Φ t x ∂law n μ = 0 := by
  by_cases k : t ⊆ s
  · simp_rw [mul_comm (cumulant μ Φ s _)]
    exact cross_zero μ m b (fun w => h (Subset.antisymm w k))
  exact cross_zero μ m b k

theorem parseval :
    ∫ x, Φ x ^ 2 ∂law n μ =
      ∑ s ∈ univ.powerset, ∫ x, cumulant μ Φ s x ^ 2 ∂law n μ := by
  let S : Finset (Finset (Fin n)) := univ.powerset
  have e (x : Fin n → X) : Φ x ^ 2 =
      ∑ s ∈ S, ∑ t ∈ S, cumulant μ Φ s x * cumulant μ Φ t x := by
    rw [sq, ← full_expansion μ Φ x, sum_mul]
    simp only [mul_sum, S]
  simp_rw [e]
  rw [integral_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ => cross_int μ m b s t]
  refine sum_congr rfl fun s hs => ?_
  rw [integral_finsetSum _ fun t _ => cross_int μ m b s t, sum_eq_single_of_mem s hs]
  · simp only [sq]
  exact fun t _ ht => orthogonal μ m b ht.symm

omit b in
theorem equivariant (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (x : Fin n → X) :
    cumulant μ Φ (s.image σ) x = cumulant μ Φ s (x ∘ σ) := by
  have a (t : Finset (Fin n)) : marginal μ Φ (t.image σ) x = marginal μ Φ t (x ∘ σ) := by
    have r (y : Fin n → X) : splice t (x ∘ σ) (y ∘ σ) = splice (t.image σ) x y ∘ σ := by
      funext i
      simp only [splice, Function.comp_apply, σ.injective.mem_finset_image]
    have h : Measurable (fun y => Φ (splice t (x ∘ σ) y)) :=
      (m.comp (mp_splice μ t).measurable).comp measurable_prodMk_left
    unfold marginal
    rw [← int_mp (mp_block μ σ.injective) h]
    simp only [r, sym]
  unfold cumulant contrast
  rw [powerset_image, sum_image (image_injective σ.injective).injOn]
  simp only [a, card_image_of_injective _ σ.injective]

theorem level_energy (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (s : Finset (Fin n)) :
    (n.choose s.card : ℝ) * (∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤ ∫ x, Φ x ^ 2 ∂law n μ := by
  let E := fun t => ∫ x, cumulant μ Φ t x ^ 2 ∂law n μ
  have d (t : Finset (Fin n)) (h : t ∈ powersetCard s.card univ) : E t = E s := by
    obtain ⟨σ,r⟩ := Equiv.Perm.exists_map_finset_eq s t (mem_powersetCard.mp h).2.symm
    rw [map_eq_image, Equiv.coe_toEmbedding] at r
    unfold E
    rw [← r]
    simp_rw [equivariant μ m sym]
    exact int_mp (mp_block μ σ.injective) ((cumulant_meas μ m s).pow_const 2)
  have k : ∑ t ∈ powersetCard s.card univ, E t =
      (n.choose s.card : ℝ) * E s := by
    rw [sum_eq_card_nsmul d, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c : powersetCard s.card (univ : Finset (Fin n)) ⊆ univ.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  change (n.choose s.card : ℝ) * E s ≤ _
  rw [← k]
  rw [parseval μ m b]
  exact sum_le_sum_of_subset_of_nonneg c (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem level_bound (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (s : Finset (Fin n)) :
    (n.choose s.card : ℝ) * (∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤ B ^ 2 := by
  refine (level_energy μ m b sym s).trans ?_
  have q : ∀ x, Φ x ^ 2 ≤ B ^ 2 := fun x => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (b x) _
  have j : Integrable (fun x => Φ x ^ 2) (law n μ) :=
    int_bound (m.pow_const 2) (fun x => (abs_of_nonneg (sq_nonneg _)).le.trans (q x))
  simpa using integral_mono j (integrable_const _) q

/-- Feng–Wang, Lemma 2.4 at a fixed time. The bound is independent of the
one-particle law. Take B = ‖φ‖∞^k for the backward solution. -/
theorem lemma_2_4 (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (hB : 0 ≤ B) (s : Finset (Fin n)) :
    √(∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤ B / √(n.choose s.card : ℝ) := by
  have p : 0 < n.choose s.card :=
    Nat.choose_pos (by simpa using card_le_univ s)
  have d : 0 < (n.choose s.card : ℝ) := by exact_mod_cast p
  have a := Real.sqrt_le_sqrt (level_bound μ m b sym s)
  rw [Real.sqrt_mul d.le, Real.sqrt_sq hB, mul_comm] at a
  exact (le_div_iff₀ (Real.sqrt_pos.2 d)).mpr a

/-- Subtracting any constant leaves nonempty clusters unchanged. -/
theorem shift (hs : s.Nonempty) (c : ℝ) (x : Fin n → X) :
    cumulant μ (fun y => Φ y - c) s x = cumulant μ Φ s x := by
  have d (t : Finset (Fin n)) :
      marginal μ (fun y => Φ y - c) t x = marginal μ Φ t x - c := by
    have h : Measurable (fun y => Φ (splice t x y)) :=
      (m.comp (mp_splice μ t).measurable).comp measurable_prodMk_left
    unfold marginal
    rw [integral_sub (int_bound h (fun y => b (splice t x y))) (integrable_const _)]
    simp
  have a : contrast (fun _ : Finset (Fin n) => c) s = 0 := by
    obtain ⟨i,hi⟩ := hs
    rw [← insert_erase hi, contrast_insert _ (notMem_erase _ _), sub_self]
  unfold cumulant contrast
  simp only [d, mul_sub, sum_sub_distrib]
  exact sub_eq_self.mpr a

/-- Taking c to be the product mean gives the variance bound at each
positive level of the expansion. -/
theorem level_fluctuation (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (hs : s.Nonempty) (c : ℝ) :
    (n.choose s.card : ℝ) * (∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤
      ∫ x, (Φ x - c) ^ 2 ∂law n μ := by
  have z (x) : |Φ x - c| ≤ B + |c| :=
    (abs_sub _ _).trans (add_le_add (b x) le_rfl)
  have e := level_energy μ (Φ := fun y => Φ y - c) (m.sub measurable_const) z
    (fun σ x => congrArg (· - c) (sym σ x)) s
  simp only [shift μ m b hs] at e
  exact e

/-- First-order estimate used in Proposition 2.3. -/
theorem rescaled_one (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (hs : s.card = 1) (c : ℝ) :
    (∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤ ∫ x, (Φ x - c) ^ 2 ∂law n μ := by
  have lo : 1 ≤ n := by simpa [hs] using card_le_univ s
  have u : (1 : ℝ) ≤ n := by exact_mod_cast lo
  have a := level_fluctuation μ m b sym (s := s) (card_pos.mp (by omega)) c
  rw [hs, Nat.choose_one_right] at a
  exact (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) u).trans a

/-- Second-order estimate. The factor N survives squaring since
N² ≤ 4·binom(N,2) for N ≥ 2. -/
theorem rescaled_two (sym : ∀ (σ : Equiv.Perm (Fin n)) x, Φ (x ∘ σ) = Φ x)
    (hs : s.card = 2) (c : ℝ) :
    (n:ℝ)^2 * (∫ x, cumulant μ Φ s x ^ 2 ∂law n μ) ≤
      4 * ∫ x, (Φ x - c) ^ 2 ∂law n μ := by
  have lo : 2 ≤ n := by simpa [hs] using card_le_univ s
  have u : (2 : ℝ) ≤ n := by exact_mod_cast lo
  have d := level_fluctuation μ m b sym (s := s) (card_pos.mp (by omega)) c
  rw [hs, Nat.cast_choose_two] at d
  have p : 0 ≤ ∫ x, cumulant μ Φ s x ^ 2 ∂law n μ :=
    integral_nonneg fun _ => sq_nonneg _
  have j : (n:ℝ)^2 ≤ 4 * ((n:ℝ) * ((n:ℝ)-1) / 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sub_nonneg.mpr u)]
  refine (mul_le_mul_of_nonneg_right j p).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left d (by norm_num)

end KacLandau.Cluster
end
