import KacLandau.Variance

/-!
# A law of large numbers for ordered pairs

We keep the normalization N² and drop the diagonal. Indicators of the four
possible overlaps suffice to count the nonzero covariance terms. The limiting
result for nonnegative kernels only needs a first moment.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {g : X × X → ℝ} {n : ℕ}

def off (g : X × X → ℝ) (i j : Fin n) (x : Fin n → X) : ℝ :=
  if i = j then 0 else g (x i, x j)

def pairAvg (g : X × X → ℝ) (x : Fin n → X) : ℝ :=
  (∑ i, ∑ j, off g i j x) / (n:ℝ)^2

theorem off_int (hg : Integrable g (μ.prod μ)) (i j : Fin n) :
    Integrable (off g i j) (law n μ) := by
  unfold off
  by_cases h : i = j
  · simp [h]
  · simpa only [h, ↓reduceIte, Function.comp_def] using
      (mp_pair μ h).integrable_comp_of_integrable hg

theorem off_sq_int (hg : Integrable (fun x => g x ^ 2) (μ.prod μ)) (i j : Fin n) :
    Integrable (fun x => (off g i j x)^2) (law n μ) := by
  unfold off
  by_cases h : i = j
  · simp [h]
  · simpa only [h, ↓reduceIte, Function.comp_def] using
      (mp_pair μ h).integrable_comp_of_integrable hg

theorem integral_off (hg : Integrable g (μ.prod μ)) (i j : Fin n) :
    ∫ x, off g i j x ∂law n μ = if i = j then 0 else ∫ z, g z ∂μ.prod μ := by
  unfold off
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact mp_int (mp_pair μ h) hg

theorem pairAvg_int (hg : Integrable g (μ.prod μ)) (n : ℕ) :
    Integrable (fun x => pairAvg g x) (law n μ) :=
  (integrable_finsetSum univ (fun i _ =>
    integrable_finsetSum univ (fun j _ => off_int hg i j))).div_const _

omit [MeasurableSpace X] in
theorem pairAvg_nonneg (h : ∀ z, 0 ≤ g z) (x : Fin n → X) : 0 ≤ pairAvg g x := by
  apply div_nonneg _ (sq_nonneg _)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by unfold off; split; exact le_rfl; exact h _

theorem integral_pairAvg_le (hg : Integrable g (μ.prod μ)) (h : 0 ≤ ∫ z, g z ∂μ.prod μ) (n : ℕ) :
    ∫ x, pairAvg g x ∂law n μ ≤ ∫ z, g z ∂μ.prod μ := by
  unfold pairAvg
  rw [integral_div, integral_finsetSum univ fun i _ =>
    integrable_finsetSum univ fun j _ => off_int hg i j]
  simp_rw [integral_finsetSum univ fun j _ => off_int hg _ j, integral_off hg]
  by_cases nn : n = 0
  · simpa [nn] using h
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∫ z, g z ∂μ.prod μ :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> first | exact h | exact le_rfl
    _ = _ := by simp; ring

private theorem pair_bound (hg : Integrable g (μ.prod μ)) (h0 : ∫ z, g z ∂μ.prod μ = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ z, |g z| ≤ A) (i j : Fin n) :
    ∑ s : Fin n × Fin n, ∫ x, off g i j x * off g s.1 s.2 x ∂law n μ ≤
      4 * n * A^2 := by
  have b (i j : Fin n) (x : Fin n → X) : |off g i j x| ≤ A := by
    unfold off
    split
    · simpa using ha
    · exact hb _
  have c (l r : Fin n) :
      ∫ x, off g i j x * off g l r x ∂law n μ ≤ A^2 := by
    have h := integral_mono ((off_int hg i j).mul_bdd (off_int hg l r).aestronglyMeasurable
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact b l r x)))
      (integrable_const (A^2)) (fun x =>
        (le_abs_self _).trans (by rw [abs_mul, sq]; gcongr <;> exact b _ _ _))
    simpa using h
  let d (u v : Fin n) := if u = v then A^2 else (0:ℝ)
  have dp (u v : Fin n) : 0 ≤ d u v := by unfold d; split <;> positivity
  have aux (l r : Fin n) :
      ∫ x, off g i j x * off g l r x ∂law n μ ≤
        d i l + d i r + d j l + d j r := by
    have a := dp i l
    have a' := dp i r
    have b' := dp j l
    have b'' := dp j r
    by_cases il : i = l
    · rw [show d i l = A^2 by simp [d, il]]
      linarith [c l r]
    by_cases ir : i = r
    · rw [show d i r = A^2 by simp [d, ir]]
      linarith [c l r]
    by_cases jl : j = l
    · rw [show d j l = A^2 by simp [d, jl]]
      linarith [c l r]
    by_cases jr : j = r
    · rw [show d j r = A^2 by simp [d, jr]]
      linarith [c l r]
    have hz : ∫ x, off g i j x * off g l r x ∂law n μ = 0 := by
      by_cases ij : i = j
      · simp [off, ij]
      by_cases lr : l = r
      · simp [off, lr]
      simp only [off, ij, lr, ↓reduceIte]
      exact (independent_mul (u := fun x : Fin n → X => (x i,x j))
        (v := fun x => (x l,x r)) (mp_pairs μ ij lr il ir jl jr) hg hg).trans
        (by rw [h0, zero_mul])
    rw [hz]
    linarith
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun l _ => sum_le_sum (fun r _ => aux l r))).trans ?_
  simp [sum_add_distrib, d]
  nlinarith

theorem pairAvg_abs_le (hg : Integrable g (μ.prod μ)) (h0 : ∫ z, g z ∂μ.prod μ = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ z, |g z| ≤ A) (n : ℕ) :
    ∫ x, |pairAvg g x| ∂law n μ ≤ √(4 * A^2 / n) := by
  have hg₂ : Integrable (fun z => g z ^ 2) (μ.prod μ) := by
    simpa only [sq] using hg.mul_bdd hg.aestronglyMeasurable
      (ae_of_all _ fun z => show ‖g z‖ ≤ A by rw [Real.norm_eq_abs]; exact hb z)
  have h := sum_abs_bound (fun s : Fin n × Fin n => off g s.1 s.2)
    (fun s => off_int hg s.1 s.2) (fun s => off_sq_int hg₂ s.1 s.2)
    (fun s => pair_bound hg h0 ha hb s.1 s.2)
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  simp only [pairAvg,abs_div, abs_of_nonneg (sq_nonneg (n:ℝ))]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
  by_cases nn : n = 0
  · simp [nn]
  rw [show √((n:ℝ) * n * (4*n*A^2)) / (n:ℝ)^2 =
      √((n:ℝ) * n * (4*n*A^2) / ((n:ℝ)^2)^2) by
        rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]]
  apply Real.sqrt_le_sqrt
  field_simp
  linarith


omit [MeasurableSpace X] in
theorem pairAvg_le {f : X × X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z, g z ≤ f z + c) (x : Fin n → X) : pairAvg g x ≤ pairAvg f x + c := by
  by_cases nn : n = 0
  · simp [pairAvg,nn,hc]
  have b (i j : Fin n) : off g i j x ≤ off f i j x + c := by
    unfold off
    split
    · simp [hc]
    · exact h _
  unfold pairAvg
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => b i j).trans ?_
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [MeasurableSpace X] in
theorem pairAvg_add (f : X × X → ℝ) (x : Fin n → X) :
    pairAvg (fun z => g z + f z) x = pairAvg g x + pairAvg f x := by
  have h (i j : Fin n) : off (fun z => g z + f z) i j x = off g i j x + off f i j x := by
    unfold off
    split <;> simp
  simp only [pairAvg,h,sum_add_distrib, add_div]

def excess (μ : Measure X) (g : X × X → ℝ) (x : Fin n → X) :=
  max (pairAvg g x - ∫ z, g z ∂μ.prod μ) 0

theorem excess_int (hg : Integrable g (μ.prod μ)) (n : ℕ) :
    Integrable (fun x => excess μ g x) (law n μ) :=
  ((pairAvg_int hg n).sub (integrable_const _)).sup (integrable_const _)

theorem excess_nonneg (μ : Measure X) (g : X × X → ℝ) (x : Fin n → X) : 0 ≤ excess μ g x :=
  le_max_right _ _

theorem integral_excess_le (hg : Integrable g (μ.prod μ)) (h : ∀ z, 0 ≤ g z) (n : ℕ) :
    ∫ x, excess μ g x ∂law n μ ≤ ∫ z, g z ∂μ.prod μ := by
  have m : 0 ≤ ∫ z, g z ∂μ.prod μ := integral_nonneg h
  exact (integral_mono (excess_int hg n) (pairAvg_int hg n)
    fun x => max_le (sub_le_self _ m) (pairAvg_nonneg h x)).trans (integral_pairAvg_le hg m n)

private theorem excess_cut {u : X × X → ℝ} (hg : Integrable g (μ.prod μ))
    (hu : Integrable u (μ.prod μ)) (h : ∀ z, 0 ≤ u z) (l : ∀ z, u z ≤ g z)
    (A : ℝ) (ha : 0 ≤ A) (hb : ∀ z, u z ≤ A) (n : ℕ) :
    ∫ x, excess μ g x ∂law n μ ≤ √(4*A^2/n) + ∫ z, (g z - u z) ∂μ.prod μ := by
  let c := ∫ z, u z ∂μ.prod μ
  have hc : 0 ≤ c := integral_nonneg h
  have hc' : c ≤ A := by
    simpa [c] using integral_mono hu (integrable_const A) hb
  let f := fun z => u z - c
  let r := fun z => g z - u z
  have hf : Integrable f (μ.prod μ) := hu.sub (integrable_const c)
  have hr : Integrable r (μ.prod μ) := hg.sub hu
  have h0 : ∫ z, f z ∂μ.prod μ = 0 := by
    unfold f c
    rw [integral_sub hu (integrable_const _)]
    simp
  have bm := pairAvg_abs_le hf h0 ha
    (fun z => abs_le.mpr ⟨by unfold f; linarith [h z],by unfold f; linarith [hb z]⟩) n
  have rp (z) : 0 ≤ r z := sub_nonneg.mpr (l z)
  have b (x : Fin n → X) : excess μ g x ≤ |pairAvg f x| + pairAvg r x := by
    have b₁ := pairAvg_le (g := g) (f := fun z => f z + r z) hc
      (fun z => by unfold f r; linarith) x
    rw [pairAvg_add] at b₁
    have b₂ : c ≤ ∫ z, g z ∂μ.prod μ := integral_mono hu hg l
    exact max_le (by linarith [le_abs_self (pairAvg f x)]) (add_nonneg (abs_nonneg _) (pairAvg_nonneg rp x))
  refine (integral_mono (excess_int hg n) ((pairAvg_int hf n).abs.add (pairAvg_int hr n)) b).trans ?_
  rw [integral_add' (pairAvg_int hf n).abs (pairAvg_int hr n)]
  exact add_le_add bm (integral_pairAvg_le hr (integral_nonneg rp) n)

/-- The first-moment version of the pair estimate. No fourth moment of the
two-body defect will be required when this is used on its square. -/
theorem excess_lim (hg : Integrable g (μ.prod μ)) (h : ∀ z, 0 ≤ g z) :
    Tendsto (fun n => ∫ x, excess μ g x ∂law n μ) atTop (𝓝 0) := by
  let u (m : ℕ) := fun z => min (g z) (m:ℝ)
  have hu (m) : Integrable (u m) (μ.prod μ) := hg.inf (integrable_const _)
  have hu₀ (m) (z) : 0 ≤ u m z := le_min (h z) (Nat.cast_nonneg m)
  have hu₁ (m) (z) : u m z ≤ g z := min_le_left _ _
  have ht : Tendsto (fun m => ∫ z, (g z - u m z) ∂μ.prod μ) atTop (𝓝 0) := by
    have ht' := tendsto_integral_of_dominated_convergence (F := fun m z => g z - u m z)
      (f := fun _ => (0:ℝ)) g (fun m => (hg.sub (hu m)).aestronglyMeasurable) hg
      (fun m => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hu₁ m z))]
        exact sub_le_self _ (hu₀ m z))
      (ae_of_all _ fun z => tendsto_const_nhds.congr' (by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g z))]
          with m hm
        simp [u,min_eq_left hm]))
    simpa using ht'
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg (excess_nonneg μ g)), fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  have d : Tendsto (fun n : ℕ => √(4*(m:ℝ)^2/n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (tendsto_natCast_atTop_atTop.const_div_atTop (4*(m:ℝ)^2)).sqrt
  filter_upwards [d.eventually (gt_mem_nhds (half_pos he))] with n hn
  exact (excess_cut hg (hu m) (hu₀ m) (hu₁ m) _ (Nat.cast_nonneg m)
    (fun z => min_le_right _ _) n).trans_lt (by linarith)

end KacLandau
end
