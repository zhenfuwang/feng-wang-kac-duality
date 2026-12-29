import KacLandau.HierarchyEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairings in the energy estimate of Section 4

The two Cauchy–Schwarz estimates keep the ordered kernel and the precise
coefficient √((n+1)(n+2)). The first coordinate is used for the distinguished
velocity after relabelling, and the other n−1 coordinates are integrated out.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

private theorem pairing_bound {ν : Measure X} {a b : X → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    |∫ x, a x * b x ∂ν| ≤ √(∫ x, a x ^ 2 ∂ν) * √(∫ x, b x ^ 2 ∂ν) := by
  have e := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (μ := ν) (by simpa only [ENNReal.ofReal_ofNat] using ha)
    (by simpa only [ENNReal.ofReal_ofNat] using hb)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using e

private theorem sections {ν : Measure X} {μ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {a : Z × X → ℝ} (ha : MemLp a 2 (μ.prod ν)) :
    ∀ᵐ z ∂μ, MemLp (fun x => a (z,x)) 2 ν := by
  filter_upwards [ha.integrable_sq.prod_right_ae, (ha.integrable (by norm_num)).prod_right_ae]
    with z h m
  exact (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr h

private theorem contraction {ν : Measure X} {μ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {V : Z → ℝ} {g h : Z × X → ℝ} (hv : MemLp V 2 μ)
    (hg : MemLp g 2 (μ.prod ν)) (hh : MemLp h 2 (μ.prod ν))
    (hi : Integrable (fun z => (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν)) μ) :
    |∫ z, V z * (∫ x, g (z,x) * h (z,x) ∂ν) ∂μ| ≤
      √(∫ z, V z ^ 2 ∂μ) *
        √(∫ z, (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν) ∂μ) := by
  let C (z : Z) := ∫ x, g (z,x) * h (z,x) ∂ν
  have m : AEStronglyMeasurable C μ :=
    (hg.integrable_mul hh).integral_prod_left.aestronglyMeasurable
  have d : ∀ᵐ z ∂μ, C z^2 ≤ (∫ x, g (z,x)^2 ∂ν) * (∫ x, h (z,x)^2 ∂ν) := by
    filter_upwards [sections hg,sections hh] with z gz hz
    have p := sq_of_abs (pairing_bound gz hz)
    rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at p
    exact p
  have k : Integrable (fun z => C z ^ 2) μ :=
    hi.mono_nonneg (m.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) d
  exact (pairing_bound hv ((memLp_two_iff_integrable_sq m).mpr k)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_mono_ae k hi d))
      (Real.sqrt_nonneg _))

/-- Inserting one velocity at the first label. -/
def prependVelocity {n : ℕ} (v : Velocity) (x : Config n) : Config (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) 0).symm (v,x)

variable {n : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {V : Velocity × Velocity → ℝ} {c : Config n → ℝ}

theorem mp_insert (μ : Measure Velocity) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun z : Velocity × Config n => prependVelocity z.1 z.2)
      (μ.prod (law n μ)) (law (n+1) μ) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm

theorem mp_insert_two (μ : Measure Velocity) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun z : (Velocity × Velocity) × Config n =>
      prependVelocity z.1.1 (prependVelocity z.1.2 z.2)) ((μ.prod μ).prod (law n μ)) (law (n+2) μ) :=
  (mp_insert μ (n+1)).comp (((MeasurePreserving.id μ).prod (mp_insert μ n)).comp
    (measurePreserving_prodAssoc μ μ (law n μ)))

/-- Squared weighted norm on n configurations. -/
def normSq (μ : Measure Velocity) {n : ℕ} (c : Config n → ℝ) :=
  ∫ x, c x ^ 2 ∂law n μ

/-- The norm Λ of the ordered interaction. -/
def rate (μ : Measure Velocity) (V : Velocity × Velocity → ℝ) :=
  √(∫ z, V z ^ 2 ∂μ.prod μ)

/-- Energy pairing within a level. It is absent at level zero. -/
def sameLevel (μ : Measure Velocity) (V : Velocity × Velocity → ℝ) :
    {n : ℕ} → (Config n → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, c => ∫ z, V z * (∫ x, c (prependVelocity z.1 x) * c (prependVelocity z.2 x) ∂law k μ) ∂μ.prod μ

/-- Energy pairing with the level two steps higher. -/
def higherLevel (μ : Measure Velocity) (V : Velocity × Velocity → ℝ)
    {n : ℕ} (c : Config n → ℝ) (d : Config (n+2) → ℝ) :=
  ∫ z, V z * (∫ x, c x * d (prependVelocity z.1 (prependVelocity z.2 x)) ∂law n μ) ∂μ.prod μ

theorem sameLevel_bound (hv : MemLp V 2 (μ.prod μ)) (hc : MemLp c 2 (law n μ)) :
    |sameLevel μ V c| ≤ rate μ V * normSq μ c := by
  cases n with
  | zero =>
    rw [sameLevel,abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  | succ n =>
    let C := fun z : Velocity × Config n => c (prependVelocity z.1 z.2)
    let B := fun v => ∫ x, c (prependVelocity v x) ^ 2 ∂law n μ
    have i : Integrable (fun z => C z ^ 2) (μ.prod (law n μ)) :=
      (mp_insert μ n).integrable_comp_of_integrable hc.integrable_sq
    have b : Integrable B μ := i.integral_prod_left
    have j : (∫ v, B v ∂μ) = normSq μ c :=
      (integral_prod _ i).symm.trans (mp_int (mp_insert μ n) hc.integrable_sq)
    have g : MemLp (fun z : (Velocity × Velocity) × Config n => c (prependVelocity z.1.1 z.2)) 2
        ((μ.prod μ).prod (law n μ)) :=
      (hc.comp_measurePreserving (mp_insert μ n)).comp_measurePreserving
        (measurePreserving_fst.prod (MeasurePreserving.id _))
    have h : MemLp (fun z : (Velocity × Velocity) × Config n => c (prependVelocity z.1.2 z.2)) 2
        ((μ.prod μ).prod (law n μ)) :=
      (hc.comp_measurePreserving (mp_insert μ n)).comp_measurePreserving
        (measurePreserving_snd.prod (MeasurePreserving.id _))
    refine (contraction hv g h (b.mul_prod b)).trans_eq ?_
    change rate μ V * √(∫ z, B z.1 * B z.2 ∂μ.prod μ) = _
    rw [integral_prod_mul,j,← sq,Real.sqrt_sq (show 0 ≤ normSq μ c from
      integral_nonneg fun _ => sq_nonneg _)]

theorem higherLevel_bound {d : Config (n+2) → ℝ}
    (hv : MemLp V 2 (μ.prod μ)) (hc : MemLp c 2 (law n μ)) (hd : MemLp d 2 (law (n+2) μ)) :
    |higherLevel μ V c d| ≤ rate μ V * √(normSq μ c * normSq μ d) := by
  have g : MemLp (fun z : (Velocity × Velocity) × Config n => c z.2) 2
      ((μ.prod μ).prod (law n μ)) := hc.comp_measurePreserving measurePreserving_snd
  have h := hd.comp_measurePreserving (mp_insert_two μ n)
  have i := h.integrable_sq
  refine (contraction hv g h (i.integral_prod_left.const_mul (normSq μ c))).trans_eq ?_
  change rate μ V * √(∫ z, normSq μ c *
    (∫ x, d (prependVelocity z.1 (prependVelocity z.2 x)) ^ 2 ∂law n μ) ∂μ.prod μ) = _
  rw [integral_const_mul]
  exact congrArg (fun u => rate μ V * √(normSq μ c * u))
    ((integral_prod _ i).symm.trans (mp_int (mp_insert_two μ n) hd.integrable_sq))

private theorem diffusion_diagonal (γ : ℝ) (v : Velocity) (u : Vec) :
    0 ≤ form (diffusion γ v) u u := by
  have h : 0 ≤ form (diffusion γ v) (WithLp.toLp 2 u : Velocity).ofLp
      (WithLp.toLp 2 u : Velocity).ofLp := by
    rw [diffusion_form]
    exact mul_nonneg (by positivity) (gram_nn _ _)
  exact h

theorem diffusion_young (γ : ℝ) (v : Velocity) (u w : Vec) :
    2 * form (diffusion γ v) w u ≤
      form (diffusion γ v) u u + form (diffusion γ v) w w := by
  have e : form (diffusion γ v) (u - w) (u - w) =
      form (diffusion γ v) u u + form (diffusion γ v) w w -
        (form (diffusion γ v) w u + form (diffusion γ v) u w) := by
    simp only [form,contract,outer,Pi.sub_apply,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [diffusion_form_symm γ v u w] at e
  linarith only [e,diffusion_diagonal γ v (u-w)]

/-- The gradient contribution at a distinguished label, with all
other coordinates collected in x. -/
def gradientDensity (γ : ℝ) {n : ℕ} (G : Velocity → Config n → Vec)
    (z : (Velocity × Velocity) × Config n) :=
  form (diffusion γ (z.1.1 - z.1.2)) (G z.1.1 z.2) (G z.1.1 z.2) -
    form (diffusion γ (z.1.1 - z.1.2)) (G z.1.2 z.2) (G z.1.1 z.2)

/-- Exchanging the pair of independent velocities identifies the two
diagonal terms in the quadratic estimate. -/
theorem diffusionCost_nonneg (γ : ℝ) (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (n : ℕ) (G : Velocity → Config n → Vec)
    (i : Integrable (gradientDensity γ G) ((μ.prod μ).prod (law n μ))) :
    0 ≤ ∫ z, gradientDensity γ G z ∂(μ.prod μ).prod (law n μ) := by
  let F := gradientDensity γ G
  let m := (μ.prod μ).prod (law n μ)
  let σ (z : (Velocity × Velocity) × Config n) := (z.1.swap,z.2)
  have h : MeasurePreserving σ m m :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have p (z) : 0 ≤ F z + F (σ z) := by
    rcases z with ⟨⟨v,w⟩,x⟩
    have neg : diffusion γ (w-v) = diffusion γ (v-w) := by
      funext i j
      rw [← neg_sub v w,diffusion_neg]
    simp only [F,gradientDensity,σ,Prod.swap_prod_mk,neg,
      diffusion_form_symm γ (v-w) (G v x) (G w x)]
    linarith only [diffusion_young γ (v-w) (G v x) (G w x)]
  have q := integral_nonneg (f := fun z => F z + F (σ z)) (μ := m) p
  have j : Integrable (fun z => F (σ z)) m := h.integrable_comp_of_integrable i
  change Integrable F m at i
  rw [integral_add i j,mp_int h i] at q
  change 0 ≤ ∫ z, F z ∂m
  linarith

def slotGradient {k : ℕ} (G : Fin (k+1) → Config (k+1) → Vec)
    (i : Fin (k+1)) (v : Velocity) (x : Config k) :=
  G i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Velocity) i).symm (v,x))

/-- Integrability of the gradient pairing at every label. -/
def FiniteGradient (γ : ℝ) (μ : Measure Velocity) :
    {n : ℕ} → (Fin n → Config n → Vec) → Prop
  | 0, _ => True
  | k+1, G => ∀ i, Integrable (gradientDensity γ (slotGradient G i)) ((μ.prod μ).prod (law k μ))

/-- The direction indexed by i is isolated using the original ordering of
all remaining labels. The empty level has no gradient contribution. -/
def gradientTerm (γ : ℝ) (μ : Measure Velocity) :
    {n : ℕ} → (Fin n → Config n → Vec) → ℝ
  | 0, _ => 0
  | k+1, G => ∑ i, ∫ z, gradientDensity γ (slotGradient G i) z ∂(μ.prod μ).prod (law k μ)

theorem gradientTerm_nonneg (γ : ℝ) (μ : Measure Velocity) [IsProbabilityMeasure μ]
    {n : ℕ} (G : Fin n → Config n → Vec) (hg : FiniteGradient γ μ G) :
    0 ≤ gradientTerm γ μ G := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    rw [gradientTerm]
    rw [FiniteGradient] at hg
    exact Finset.sum_nonneg fun i _ => diffusionCost_nonneg _ _ _ _ (hg i)

/-- The right side of the half-energy identity in Section 4 after
integration by parts, cancellation, and permutation of labels. -/
def production (γ : ℝ) (μ : Measure Velocity) (V : Velocity × Velocity → ℝ)
    {n : ℕ} (c : Config n → ℝ) (d : Config (n+2) → ℝ) (G : Fin n → Config n → Vec) :=
  gradientTerm γ μ G + n * sameLevel μ V c +
    √(((n:ℝ)+1)*(n+2)) * higherLevel μ V c d

theorem production_lower (γ : ℝ) (G : Fin n → Config n → Vec) {d : Config (n+2) → ℝ}
    (hv : MemLp V 2 (μ.prod μ)) (hc : MemLp c 2 (law n μ)) (hd : MemLp d 2 (law (n+2) μ))
    (hg : FiniteGradient γ μ G) :
    -(rate μ V * ((3*n+2) * normSq μ c + (n+2) * normSq μ d)) ≤
      2 * production γ μ V c d G := by
  have p : 0 ≤ rate μ V := Real.sqrt_nonneg _
  have a : 0 ≤ normSq μ c := integral_nonneg fun _ => sq_nonneg _
  have b : 0 ≤ normSq μ d := integral_nonneg fun _ => sq_nonneg _
  have e : √(((n:ℝ)+1)*(n+2)) ≤ (n:ℝ)+2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have k : √(normSq μ c * normSq μ d) ≤ (normSq μ c + normSq μ d) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (normSq μ c - normSq μ d)]⟩
  have j := ((neg_le_abs _).trans (higherLevel_bound hv hc hd)).trans
    (mul_le_mul_of_nonneg_left k p)
  have s := (neg_le_abs _).trans (sameLevel_bound hv hc)
  unfold production
  linarith only [gradientTerm_nonneg γ μ G hg,
    mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) n),
    (mul_le_mul_of_nonneg_left j (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_right e (by positivity))]

end KacLandau.Hierarchy
end
