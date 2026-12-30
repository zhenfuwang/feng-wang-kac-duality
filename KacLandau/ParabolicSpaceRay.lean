import KacLandau.ParabolicSpaceOrder
import KacLandau.ParabolicSpaceEstimate

/-! # A ray average for the spatial Sobolev estimate -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {η : ℝ → ℝ} {m : ℕ}

def line (m : ℕ) (η : ℝ → ℝ) (g u : Config n → ℝ) (x y : Config n) (t : ℝ) :=
  t^m * η t * g y * u (x + t • y)

def ray (m : ℕ) (η : ℝ → ℝ) (g u : Config n → ℝ) (x : Config n) :=
  ∫ y, ∫ t in Ioc (0:ℝ) 1, line m η g u x y t

theorem line_cont (m : ℕ) (d : Continuous η) (h : CoreTest g)
    (p : CoreTest u) (x : Config n) :
    Continuous (Function.uncurry (line m η g u x)) :=
  (((continuous_snd.pow m).mul (d.comp continuous_snd)).mul
    (h.smooth.continuous.comp continuous_fst)).mul
      (p.smooth.continuous.comp (continuous_const.add (continuous_snd.smul continuous_fst)))

theorem line_int (m : ℕ) (d : Continuous η) (h : CoreTest g)
    (p : CoreTest u) (x : Config n) :
    Integrable (Function.uncurry (line m η g u x))
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have b := (line_cont m d h p x).continuousOn.integrableOn_compact
    (μ := volume.prod volume) (h.compact.isCompact.prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  have j := b.mono_set (Set.prod_mono (Subset.refl _) Ioc_subset_Icc_self)
  rw [IntegrableOn,← Measure.prod_restrict] at j
  have e := Measure.prod_restrict (μ := (volume : Measure (Config n)))
    (ν := volume.restrict (Ioc (0:ℝ) 1)) (tsupport g) univ
  rw [Measure.restrict_univ] at e
  rw [e] at j
  refine (integrable_indicator_iff ((isClosed_tsupport _).measurableSet.prod
    MeasurableSet.univ)).mpr j |>.congr ?_
  refine ae_of_all _ fun z => ?_
  by_cases a : z.1 ∈ tsupport g
  · rw [indicator_of_mem (show z ∈ tsupport g ×ˢ (univ : Set ℝ) from ⟨a,mem_univ _⟩)]
  rw [indicator_of_notMem (fun y => a y.1)]
  simp [Function.uncurry,line,image_eq_zero_of_notMem_tsupport a]

theorem ray_bound (d : Continuous η) (h : CoreTest g) :
    ∃ C : ℝ, ∀ u : Config n → ℝ, CoreTest u → ∀ x,
      |ray (Module.finrank ℝ (Config n)) η g u x| ≤ C * lOne u := by
  obtain ⟨B,b⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨D,z⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    d.continuousOn
  let m := Module.finrank ℝ (Config n)
  refine ⟨D * B,fun u p x => ?_⟩
  rw [ray,integral_integral_swap (line_int m d h p x)]
  refine abs_integral_le_integral_abs.trans ?_
  have j := (line_int m d h p x).integral_prod_right.abs
  refine (integral_mono_ae j (integrable_const (D*B*lOne u)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have a := ((p.smooth.continuous.integrable_of_hasCompactSupport
      (μ := volume) p.compact).abs.comp_add_left x).comp_smul ht.1.ne'
    have i := ((line_cont m d h p x).comp
      (continuous_id.prodMk (continuous_const (y := t)))).integrable_of_hasCompactSupport
        (μ := volume) (HasCompactSupport.intro h.compact.isCompact (fun y hy => by
          simp [line,Function.uncurry,image_eq_zero_of_notMem_tsupport hy]))
    refine abs_integral_le_integral_abs.trans
      ((integral_mono i.abs (a.const_mul (t^m * D * B)) ?_).trans_eq ?_)
    · intro y
      change |t^m * η t * g y * u (x+t • y)| ≤ t^m * D * B * |u (x+t • y)|
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht.1.le m)]
      have e := z t (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at e
      refine mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left e (pow_nonneg ht.1.le m))
        ((Real.norm_eq_abs _).symm.le.trans (b y)) (abs_nonneg _) ?_) (abs_nonneg _)
      exact mul_nonneg (pow_nonneg ht.1.le _) ((abs_nonneg _).trans e)
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
      (fun y => |u (x+y)|) t (hR := ht.1.le),smul_eq_mul]
    erw [integral_add_left_eq_self (fun y => |u y|) x]
    change t^m * D * B * ((t^m)⁻¹ * lOne u) = _
    have l : t^m ≠ 0 := pow_ne_zero _ ht.1.ne'
    field_simp
  simp

end KacLandau.Parabolic.Interior
end
