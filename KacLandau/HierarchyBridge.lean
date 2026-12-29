import KacLandau.HierarchyTraceSequence
import KacLandau.HierarchyFourteen

/-!
# Product tests for the time-integrated signed hierarchy

Embed the test densities in the first n slots, allowing unrelated
densities on the hidden labels. On each tail of the time interval use
the ratio to the moving density as a mixed test. Domination is required
only on that tail, and the ratio is set to zero off it.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Cluster

variable {s T A B : ℝ} {n N k : ℕ} {f : Curve} {a : ScalarField}
    {g : Factors n} {W : ∀ N, ℝ → Test (Config N)} {σ : ℕ → ℕ} {v : Levels}

def prefixSet (n N : ℕ) : Labels N :=
  if h : n ≤ N then Finset.univ.image (Fin.castLE h) else ∅

def extend (g : Factors n) (P : PDF Velocity) (N : ℕ) : Factors N :=
  fun i => if h : i.val < n then g ⟨i.val,h⟩ else P

theorem prefix_card (h : n ≤ N) : (prefixSet n N).card = n := by
  simp [prefixSet,h,Finset.card_image_of_injective _ (Fin.castLE_injective h)]

theorem project_law (h : n ≤ N) (g : Factors n) (P : PDF Velocity) :
    MeasurePreserving (fun x : Config N => x ∘ Fin.castLE h)
      (product (extend g P N)).prob (product g).prob := by
  classical
  rw [product_law,product_law]
  let e := Fin.castLE h
  let p : Fin N → Prop := fun i => i ∈ Set.range e
  let : Fintype (Subtype p) := Subtype.fintype p
  let b : Fin n ≃ Subtype p := Equiv.ofInjective e (Fin.castLE_injective h)
  let G (i : Fin N) := (extend g P N i).prob
  have m := measurePreserving_piEquivPiSubtypeProd G p
  have a' := (measurePreserving_piCongrLeft (fun i : Subtype p => G i) b).symm
  have u : (fun i => G (b i)) = fun i => (g i).prob := by
    funext i
    change (extend g P N (Fin.castLE h i)).prob = _
    simp [extend]
  rw [← u]
  exact a'.comp (measurePreserving_fst.comp m)

theorem prefix_pair (h : n ≤ N) (hn : 0 < n)
    (g : Factors n) (P : PDF Velocity) (f : Curve) (k : ℕ) (B : ℝ)
    (W : ∀ N, ℝ → Test (Config N)) (t : ℝ) :
    (∫ x, Compactness.scaled f (Trace.family k B W) n N t x ∂(product g).prob) =
      Scaling.weight N n * (2 * B^k * testedCumulant (extend g P N) (W N) f (prefixSet n N) t) := by
  have m : Measurable (Compactness.scaled f (Trace.family k B W) n N t) := by
    have r : Measurable (signed k B (W N t)) :=
      (measurable_const.mul (W N t).meas).sub measurable_const
    have ext : Measurable (Compactness.extend (n := n) N) := by
      refine Measurable.of_eval fun i => ?_
      by_cases e : i.val < n
      · simpa only [Compactness.extend,e,↓reduceDIte] using
          (measurable_pi_apply (X := fun _ : Fin n => Velocity) ⟨i.val,e⟩)
      simp only [Compactness.extend,e,↓reduceDIte]
      exact measurable_const
    unfold Compactness.scaled
    simp only [projected,dite_eq_left h]
    exact measurable_const.mul ((cumulant_meas _ r _).comp ext)
  have ne := Finset.card_pos.mp ((prefix_card h).trans_gt hn)
  rw [← int_mp (project_law h g P) m,testedCumulant,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Compactness.scaled]
  rw [projected_comp _ h,← Trace.signed_cumulant _ _ ne]
  simp only [Trace.family,prefixSet,h,↓reduceDIte]

def ratioTest (f : Curve) (g : Factors n) (s T : ℝ) (t : ℝ) (x : Config n) :=
  if t ∈ Ioc s T then product g x / (f t).tensor n x else 0

theorem ratio_square (h : Regular f a) (g : Factors n)
    (d : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ A * (f t).tensor n x) :
    Rows.Square f T (ratioTest f g s T) := by
  have m : Rows.Joint (ratioTest f g s T) := by
    have y := Rows.joint_tensor h n
    unfold Rows.Joint at *
    exact Measurable.ite (measurableSet_Ioc.preimage (measurable_subtype_coe.comp (posTime_meas.comp measurable_fst)))
      (((product g).meas.comp measurable_snd).div y) measurable_const
  have k (t x) : ‖ratioTest f g s T t x‖ ≤ |A| := by
    by_cases e : t ∈ Ioc s T
    · rw [ratioTest,ite_eq_left e,Real.norm_of_nonneg
        (div_nonneg ((product g).nonneg _) (((f t).tensor n).nonneg _))]
      rcases (((f t).tensor n).nonneg x).eq_or_lt with u|u
      · rw [← u,div_zero]; exact abs_nonneg _
      exact ((div_le_iff₀ u).mpr (d t e x)).trans (le_abs_self _)
    simp [ratioTest,e]
  have i (t) (ht : 0 < t) : MemLp (ratioTest f g s T t) 2 (law n (f t).prob) :=
    MemLp.of_bound (m.at_time ht).aestronglyMeasurable |A| (ae_of_all _ (k t))
  refine Rows.square_of_bound h m ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ ht => i _ ht.1) (B := fun _ => |A|^2) (integrableOn_const measure_Ioc_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa using integral_mono (i t ht.1).integrable_sq (integrable_const (A^2))
    (fun x => by simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (k t x) 2)

theorem ratio_integral (f : Curve) (g : Factors n) (hs : s ∈ Ioo 0 T)
    (d : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ A * (f t).tensor n x)
    (u : ℝ → Config n → ℝ) :
    (∫ t in Icc 0 T, Compactness.timePair f u (ratioTest f g s T) t) =
      ∫ t in s..T, ∫ x, u t x ∂(product g).prob := by
  rw [intervalIntegral.integral_of_le hs.2.le]
  have sub : Ioc s T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1.le)
  rw [← Set.inter_eq_left.mpr sub,← Measure.restrict_restrict measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases e : t ∈ Ioc s T
  · rw [indicator_of_mem e,Compactness.timePair,← PDF.prob_tensor,PDF.expect,PDF.expect]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ratioTest,e,↓reduceIte]
    rcases (((f t).tensor n).nonneg x).eq_or_lt with a'|a'
    · have z := d t e x
      rw [← a',mul_zero] at z
      rw [← a',le_antisymm z ((product g).nonneg _),zero_mul,zero_mul]
    field_simp
  simp [Compactness.timePair,ratioTest,e]

theorem prefix_limit (h : Regular f a)
    (w : TestsLimit f T (Trace.family k B W) σ v) (growth : StrictMono σ)
    (hn : 0 < n) (P : PDF Velocity) (hs : s ∈ Ioo 0 T)
    (d : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ A * (f t).tensor n x) :
    Tendsto (fun j => Scaling.weight (σ j) n * ∫ t in s..T, 2 * B^k *
      testedCumulant (extend g P (σ j)) (W (σ j)) f (prefixSet n (σ j)) t) atTop
      (𝓝 (∫ t in s..T, Trace.productPair v g t)) := by
  have y := w n _ ((ratio_square h g d).mixed h)
  simp only [ratio_integral f g hs d] at y
  refine y.congr' ?_
  filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
  simp only [prefix_pair hj hn g P,intervalIntegral.integral_const_mul]

theorem tests_congr {Φ : Family} {C : Levels} (w : TestsLimit f T Φ σ v)
    (e : ∀ n, ∀ᵐ t ∂Trace.period T, C n t =ᵐ[law n (f t).prob] v n t) :
    TestsLimit f T Φ σ C := by
  intro n g q
  have d := w n g q
  have h : (∫ t in Icc 0 T, Compactness.timePair f (C n) g t) =
      ∫ t in Icc 0 T, Compactness.timePair f (v n) g t := by
    refine integral_congr_ae ?_
    filter_upwards [e n] with t ht
    exact integral_congr_ae (ht.mul (EventuallyEq.refl _ (g t)))
  rw [h]
  exact d

end KacLandau.Hierarchy.Bridge
end
