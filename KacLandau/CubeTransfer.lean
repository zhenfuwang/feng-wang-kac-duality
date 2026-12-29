import KacLandau.Symmetrize

/-!
# A uniform test estimate

The coefficient arrays may be unbounded. The finite-size error is controlled
by a law of large numbers for the squared four-point kernel, rather than by
higher moments of the kernel.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {n : ℕ} {V : X × X → ℝ}

open Cube

def alternate (b : Bool) (z : X × X) := if b then z else z.swap

def swapBy (e : Sign (Fin n)) (z : Fin n → X × X) := fun i => alternate (e i) (z i)

theorem swap_mp (e : Sign (Fin n)) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (swapBy e) (law n (μ.prod μ)) (law n (μ.prod μ)) := by
  refine measurePreserving_pi _ _ (f := fun i => alternate (e i)) ?_
  intro i
  cases e i
  · exact ⟨measurable_swap, Measure.prod_swap⟩
  · exact MeasurePreserving.id _

def coeff (V : X × X → ℝ) (z : Fin n → X × X) (i j : Fin n) :=
  off (four V) i j z / (n:ℝ)

omit [MeasurableSpace X] in
theorem switched (z : Fin n → X × X) (e : Sign (Fin n)) :
    quad (coeff V z) e = pairSum (four V) (swapBy e z) := by
  have h (i j : Fin n) :
      bit e i * (bit e j * coeff V z i j) =
        off (four V) i j (swapBy e z) / (n:ℝ) := by
    by_cases ij : i = j
    · simp [coeff,off,ij]
    cases hi : e i <;> cases hj : e j <;>
      simp [bit,coeff,off,ij,four,swapBy,alternate,hi,hj] <;> ring
  simp only [quad,lin,mul_sum,h,pairSum,sum_div]

omit [MeasurableSpace X] in
theorem coeff_mass (z : Fin n → X × X) :
    mass (coeff V z) = pairAvg (fun r => (four V r)^2) z := by
  have h (i j : Fin n) : (off (four V) i j z)^2 =
      off (fun r => (four V r)^2) i j z := by unfold off; split <;> simp
  simp only [mass,energy,coeff,div_pow,h,pairAvg,sum_div]

def ghostError (μ : Measure X) (V : X × X → ℝ) (n : ℕ) :=
  ∫ z, excess (μ.prod μ) (fun r => (four V r)^2) z ∂law n (μ.prod μ)

namespace Centered

theorem ghostError_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (V : X × X → ℝ) (n : ℕ) :
    0 ≤ ghostError μ V n :=
  integral_nonneg (excess_nonneg _ _)

theorem ghostError_le (h : Centered μ V) (n : ℕ) :
    ghostError μ V n ≤ 16 * ∫ z, (V z)^2 ∂μ.prod μ := by
  obtain ⟨hi,hb⟩ := four_sq h.int h.int₂
  exact (integral_excess_le hi (fun _ => sq_nonneg _) n).trans hb

theorem ghostError_lim (h : Centered μ V) :
    Tendsto (ghostError μ V) atTop (𝓝 0) :=
  excess_lim (four_sq h.int h.int₂).1 (fun _ => sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem coeff_symm (h : Centered μ V) (z : Fin n → X × X) (i j : Fin n) :
    coeff V z i j = coeff V z j i := by
  by_cases ij : i = j
  · rw [ij]
  simp only [coeff,off,ij,Ne.symm ij,↓reduceIte,four]
  rw [h.symm (z i).1 (z j).1, h.symm (z i).1 (z j).2,
    h.symm (z i).2 (z j).1,h.symm (z i).2 (z j).2]
  ring

def sample (w : Test (Fin n → X)) (z : Fin n → X × X) (e : Sign (Fin n)) :=
  w (fun i => (swapBy e z i).1)

theorem point (h : Centered μ V) {b : ℝ} (hb : 1 ≤ b)
    (b₂ : 16 * (∫ z, (V z)^2 ∂μ.prod μ) ≤ b^2)
    (w : Test (Fin n → X)) {p : ℕ} (hp : 0 < p) (z : Fin n → X × X) :
    |∑ e, pairSum (four V) (swapBy e z) * sample w z e| ≤
      16 * p * (b * ((∑ e, sample w z e) + Fintype.card (Sign (Fin n)) * (1/4:ℝ)^p) +
      2 * Fintype.card (Sign (Fin n)) * excess (μ.prod μ) (fun r => (four V r)^2) z) := by
  let C := (Fintype.card (Sign (Fin n)) : ℝ)
  let G := fun r => (four V r)^2
  let E := excess (μ.prod μ) G z
  have he : 0 ≤ E := excess_nonneg _ _ _
  have m : mass (coeff V z) ≤ (b + E)^2 := by
    have a := (four_sq h.int h.int₂).2.trans b₂
    have d : pairAvg G z - (∫ r, G r ∂(μ.prod μ).prod (μ.prod μ)) ≤ E := le_max_left _ _
    rw [coeff_mass]
    change (∫ r, G r ∂(μ.prod μ).prod (μ.prod μ)) ≤ b^2 at a
    change pairAvg G z ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) he]
  have t := quad_test _ (h.coeff_symm z) (fun i => by simp [coeff,off]) p hp (b+E)
    (by linarith) m (sample w z) (fun e => w.bound _)
  simp_rw [switched] at t
  refine t.trans ?_
  have q : (∑ e, sample w z e) ≤ C := by
    simpa [C] using sum_le_card_nsmul univ (sample w z) 1 (fun e _ => w.le_one _)
  have q' : C * (1/4:ℝ)^p ≤ C :=
    mul_le_of_le_one_right (by unfold C; positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have r := mul_le_mul_of_nonneg_left (add_le_add q q') he
  rw [mul_assoc (16 * (p:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (b+E)*((∑ e, sample w z e) + C * (1/4:ℝ)^p) ≤
    b * ((∑ e, sample w z e) + C * (1/4:ℝ)^p) + 2 * C * E
  linarith


/-- The estimate is simultaneous for all measurable tests between zero and one. -/
theorem test_le (h : Centered μ V) {b : ℝ} (hb : 1 ≤ b)
    (b₂ : 16 * (∫ z, (V z)^2 ∂μ.prod μ) ≤ b^2)
    (w : Test (Fin n → X)) {p : ℕ} (hp : 0 < p) :
    |∫ x, pairSum V x * w x ∂law n μ| ≤
    16 * p * (b * ((∫ x, w x ∂law n μ) + (1/4:ℝ)^p) + 2 * ghostError μ V n) := by
  let ρ := law n (μ.prod μ)
  let C := (Fintype.card (Sign (Fin n)) : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  let q := w.comp (mp_fst μ).measurable
  let U := fun z => pairSum (four V) z * q z
  have hU : Integrable U ρ := q.mul (pairSum_int (four_int h.int) n)
  have hu (e : Sign (Fin n)) (_ : e ∈ univ) : Integrable (fun z => U (swapBy e z)) ρ :=
    (swap_mp e μ).integrable_comp_of_integrable hU
  have hw (e : Sign (Fin n)) (_ : e ∈ univ) : Integrable (fun z => sample w z e) ρ :=
    (swap_mp e μ).integrable_comp_of_integrable (q.integrable ρ)
  have e₁ : ∫ z, ∑ e, U (swapBy e z) ∂ρ = C * (∫ x, pairSum V x * w x ∂law n μ) := by
    have a (e : Sign (Fin n)) : ∫ z, U (swapBy e z) ∂ρ = ∫ x, pairSum V x * w x ∂law n μ :=
      (mp_int (swap_mp e μ) hU).trans (h.ghost_sum w)
    rw [integral_finsetSum univ hu]
    simp only [a, sum_const,card_univ,nsmul_eq_mul,C]
  have e₂ : ∫ z, ∑ e, sample w z e ∂ρ = C * (∫ x, w x ∂law n μ) := by
    have a (e : Sign (Fin n)) : ∫ z, sample w z e ∂ρ = ∫ x, w x ∂law n μ :=
      (mp_int (swap_mp e μ) (q.integrable ρ)).trans (mp_int (mp_fst μ) (w.integrable _))
    rw [integral_finsetSum univ hw]
    simp only [a, sum_const,card_univ,nsmul_eq_mul,C]
  let E := fun z : Fin n → X × X => excess (μ.prod μ) (fun r => (four V r)^2) z
  have he : Integrable E ρ := excess_int (four_sq h.int h.int₂).1 n
  have ha := ((integrable_finsetSum univ hw).add
    (integrable_const (C * (1/4:ℝ)^p))).const_mul b
  have hh := integral_mono (integrable_finsetSum univ hu).abs
    ((ha.add (he.const_mul (2 * C))).const_mul (16 * p)) (fun z => h.point hb b₂ w hp z)
  have H := abs_integral_le_integral_abs.trans hh
  rw [e₁,abs_mul,abs_of_pos hC,integral_const_mul,integral_add' ha (he.const_mul (2*C)),
    integral_const_mul,integral_const_mul,integral_add' (integrable_finsetSum univ hw)
      (integrable_const (C*(1/4:ℝ)^p)),integral_const,probReal_univ,one_smul,e₂] at H
  apply le_of_mul_le_mul_left _ hC
  exact H.trans (le_of_eq (by unfold ghostError; dsimp [E,ρ]; ring))

end Centered

/-- Pair and diagonal fluctuations in the derivative of a product law. -/
def defect (V : X × X → ℝ) (u : X → ℝ) (x : Fin n → X) :=
  pairSum V x + empirical u x

structure Control (μ : Measure X) (V : X × X → ℝ) (u : X → ℝ) (b : ℝ) : Prop where
  pair : Centered μ V
  int : Integrable u μ
  sq : Integrable (fun x => u x ^ 2) μ
  mean : ∫ x, u x ∂μ = 0
  bound : 1 + 16 * (∫ z, V z ^ 2 ∂μ.prod μ) + (∫ x, u x ^ 2 ∂μ) ≤ b

namespace Control

variable {u : X → ℝ} {b : ℝ}

def remainder (μ : Measure X) (V : X × X → ℝ) (u : X → ℝ) (n : ℕ) :=
  2 * ghostError μ V n + ∫ x, |empirical u x| ∂law n μ

omit [IsProbabilityMeasure μ] in
theorem one_le (h : Control μ V u b) : 1 ≤ b := by
  linarith [h.bound, integral_nonneg (μ := μ.prod μ) (f := fun z => V z ^ 2) (fun z => sq_nonneg (V z)),
    integral_nonneg (μ := μ) (f := fun x => u x ^ 2) (fun x => sq_nonneg (u x))]

theorem remainder_lim (h : Control μ V u b) : Tendsto (remainder μ V u) atTop (𝓝 0) := by
  unfold remainder
  simpa using (h.pair.ghostError_lim.const_mul 2).add
    (empirical_abs_lim h.int h.sq h.mean)

theorem remainder_le (h : Control μ V u b) (n : ℕ) : remainder μ V u n ≤ 2*b := by
  have a := h.pair.ghostError_le n
  have d := empirical_abs h.int h.sq h.mean n
  have t : 0 ≤ ∫ x, u x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (∫ x, u x ^ 2 ∂μ) / n ≤ ∫ x, u x ^ 2 ∂μ := by
    by_cases hn : n = 0
    · simpa [hn] using t
    exact div_le_self t (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have g : ∫ x, |empirical u x| ∂law n μ ≤ 1 + ∫ x, u x ^ 2 ∂μ :=
    d.trans (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  unfold remainder
  linarith [h.bound]

theorem int_defect (h : Control μ V u b) (n : ℕ) :
    Integrable (fun x => defect V u x) (law n μ) :=
  (pairSum_int h.pair.int n).add (empirical_int h.int n)

theorem test_le (h : Control μ V u b) (w : Test (Fin n → X)) {p : ℕ} (hp : 0 < p) :
    |∫ x, defect V u x * w x ∂law n μ| ≤
      16 * p * (b * ((∫ x, w x ∂law n μ) + (1/4:ℝ)^p) + remainder μ V u n) := by
  have b₂ : 16 * (∫ z, V z ^ 2 ∂μ.prod μ) ≤ b^2 := by
    nlinarith [h.bound,h.one_le, integral_nonneg (μ := μ) (f := fun x => u x ^ 2) (fun x => sq_nonneg (u x))]
  have z := h.pair.test_le h.one_le b₂ w hp
  have he := empirical_int h.int n
  have t : |∫ x, empirical u x * w x ∂law n μ| ≤ ∫ x, |empirical u x| ∂law n μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono (w.mul he).abs he.abs fun x => ?_)
    rw [abs_mul,abs_of_nonneg (w.nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (w.le_one x)
  simp only [defect, add_mul]
  rw [integral_add (w.mul (pairSum_int h.pair.int n)) (w.mul he)]
  refine (abs_add_le _ _).trans ((add_le_add z t).trans ?_)
  have k : (1:ℝ) ≤ p := by exact_mod_cast hp
  have s : 0 ≤ ∫ x, |empirical u x| ∂law n μ := integral_nonneg fun _ => abs_nonneg _
  unfold remainder
  nlinarith

theorem crude (h : Control μ V u b) (w : Test (Fin n → X)) :
    |∫ x, defect V u x * w x ∂law n μ| ≤ 64 * b := by
  have iw : ∫ x, w x ∂law n μ ≤ 1 := by
    simpa using integral_mono (w.integrable (law n μ)) (integrable_const (1:ℝ)) w.le_one
  refine (h.test_le w (p := 1) (by decide)).trans ?_
  have q := h.remainder_le n
  push_cast
  rw [pow_one]
  nlinarith [h.one_le]

end Control
end KacLandau
end
