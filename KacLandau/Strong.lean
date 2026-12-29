import KacLandau.Contiguity
import KacLandau.Marginal

/-!
# Strong convergence from contiguity

Average an arbitrary N-dependent test of k coordinates over disjoint blocks.
Under the product law its centered average tends to zero in absolute mean.
Exchangeability identifies the expectation of the same average under the
particle law with the test against a single marginal.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau

variable {k n : ℕ}

def slot (i : Fin (n / k)) (j : Fin k) : Fin n :=
  ⟨i.val * k + j.val, by
    have h := Nat.mul_le_mul_right k i.isLt
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left j.isLt _).trans_le (h.trans (Nat.div_mul_le_self _ _))⟩

theorem slot_inj (i : Fin (n / k)) : Function.Injective (slot i) := by
  intro u v h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem slot_ne {i j : Fin (n / k)} (h : i ≠ j) (r s : Fin k) : slot i r ≠ slot j s := by
  have a (i j : Fin (n/k)) (h : i < j) (r s : Fin k) : slot i r < slot j s := by
    have m := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from h)
    rw [Nat.succ_mul] at m
    exact (Nat.add_lt_add_left r.isLt _).trans_le (m.trans (Nat.le_add_right _ s.val))
  rcases h.lt_or_gt with u | u
  · exact (a i j u r s).ne
  · exact (a j i u s r).ne'

namespace Test
variable {X : Type*} [MeasurableSpace X] (w : Test X)
variable (μ : Measure X) [IsProbabilityMeasure μ]

def centered (x : X) := w x - ∫ y, w y ∂μ

theorem center_int : Integrable (w.centered μ) μ :=
  (w.integrable μ).sub (integrable_const _)

theorem center_mean : ∫ x, w.centered μ x ∂μ = 0 := by
  rw [show w.centered μ = fun x => w x - ∫ y, w y ∂μ from rfl,
    integral_sub (w.integrable μ) (integrable_const _)]
  simp

theorem center_bound (x) : |w.centered μ x| ≤ 1 := by
  have a : ∫ x, w x ∂μ ≤ 1 := by
    simpa using integral_mono (w.integrable μ) (integrable_const (1:ℝ)) w.le_one
  have b : 0 ≤ ∫ x, w x ∂μ := integral_nonneg w.nonneg
  unfold centered
  exact abs_le.mpr ⟨by linarith [w.nonneg x],by linarith [w.le_one x]⟩

theorem center_sq : Integrable (fun x => w.centered μ x ^ 2) μ ∧
    (∫ x, w.centered μ x ^ 2 ∂μ) ≤ 1 := by
  have hi := w.center_int μ
  have h : Integrable (fun x => w.centered μ x ^ 2) μ := by
    simpa only [sq] using hi.mul_bdd hi.aestronglyMeasurable
      (ae_of_all μ fun x => show ‖w.centered μ x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact w.center_bound μ x)
  refine ⟨h,?_⟩
  have b (x) : w.centered μ x ^ 2 ≤ 1 := by nlinarith [sq_abs (w.centered μ x),w.center_bound μ x,abs_nonneg (w.centered μ x)]
  simpa using integral_mono h (integrable_const (1:ℝ)) b

end Test

section Blocks
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def blockMean (w : Test (Fin k → X)) (x : Fin n → X) :=
  (∑ i : Fin (n/k), w.centered (law k μ) (x ∘ slot i)) / (n / k : ℕ)

def blockTest (w : Test (Fin k → X)) (n : ℕ) : Test (Fin n → X) where
  val x := |blockMean μ w x|
  meas := by
    simp_rw [← Real.norm_eq_abs]
    have m : Measurable (w.centered (law k μ)) := w.meas.sub measurable_const
    exact ((measurable_fun_sum _ fun i _ => m.comp
      (mp_block μ (slot_inj (n := n) (k := k) i)).measurable).div_const _).norm
  bound x := by
    refine ⟨abs_nonneg _,?_⟩
    unfold blockMean
    rw [abs_div,Nat.abs_cast]
    by_cases h : n / k = 0
    · simp [h]
    apply (div_le_iff₀ (by positivity : 0 < ((n/k:ℕ):ℝ))).mpr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_card_nsmul (univ : Finset (Fin (n/k)))
      (fun i => |w.centered (law k μ) (x ∘ slot i)|) 1 (fun _ _ => w.center_bound _ _)

theorem block_estimate (w : Test (Fin k → X)) (n : ℕ) :
    (∫ x, blockTest μ w n x ∂law n μ) ≤ √(1 / ((n/k:ℕ):ℝ)) := by
  have c := w.center_sq (law k μ)
  have r := avg_abs_bound (fun (i : Fin (n/k)) (x : Fin n → X) => x ∘ slot i)
    (fun i => mp_block μ (slot_inj i))
    (fun i j hij => mp_blocks μ (slot_inj i) (slot_inj j) (slot_ne hij))
    (w.center_int (law k μ)) c.1 (w.center_mean (law k μ)) c.2
  rw [Fintype.card_fin] at r
  exact r

theorem block_vanish (hk : 0 < k) (w : ℕ → Test (Fin k → X)) :
    Tendsto (fun n => ∫ x, blockTest μ (w n) n x ∂law n μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg (blockTest μ (w n) n).nonneg)
    (fun n => block_estimate μ (w n) n) ?_
  have h : Tendsto (fun n : ℕ => ((n/k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hk.ne')
  simpa only [Real.sqrt_zero] using (h.const_div_atTop 1).sqrt

theorem block_bound {P : Measure (Fin n → X)} [IsProbabilityMeasure P]
    {Q : Measure (Fin k → X)} [IsProbabilityMeasure Q]
    (mp : ∀ i : Fin (n/k), MeasurePreserving (fun x => x ∘ slot i) P Q)
    (hk : 0 < k) (hn : k ≤ n) (w : Test (Fin k → X)) :
    |(∫ y, w y ∂Q) - (∫ y, w y ∂law k μ)| ≤ (∫ x, blockTest μ w n x ∂P) := by
  have d := Nat.div_pos hn hk
  have fi : Integrable (w.centered (law k μ)) Q := (w.integrable Q).sub (integrable_const _)
  have eq : ∫ x, blockMean μ w x ∂P = (∫ y, w y ∂Q) - ∫ y, w y ∂law k μ := by
    unfold blockMean
    rw [integral_div,integral_finsetSum (f := fun i x => w.centered (law k μ) (x ∘ slot i))
      univ fun i _ => (mp i).integrable_comp_of_integrable fi]
    simp_rw [mp_int (mp _) fi]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by positivity : ((n/k:ℕ):ℝ) ≠ 0)]
    simp only [Test.centered,integral_sub (w.integrable Q) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  rw [← eq]
  exact abs_integral_le_integral_abs

end Blocks

namespace PDF
variable {X : Type*} [MeasureSpace X]

def dist₁ (f g : PDF X) := ∫ x, |f x - g x|

theorem dist₁_nonneg (f g : PDF X) : 0 ≤ f.dist₁ g := integral_nonneg (fun _ => abs_nonneg _)

def region (f g : PDF X) : Test X := Test.ofSet (measurableSet_le g.meas f.meas)

theorem dist₁_eq (f g : PDF X) :
    f.dist₁ g = 2 * ((∫ x, f.region g x ∂f.prob) - ∫ x, f.region g x ∂g.prob) := by
  rw [f.expect,g.expect,← integral_sub ((f.region g).mul f.int) ((f.region g).mul g.int),
    ← integral_const_mul]
  have z : ∫ x, f x - g x = 0 := by rw [integral_sub f.int g.int,f.mass,g.mass,sub_self]
  unfold dist₁
  rw [← add_zero (∫ x, |f x - g x|), ← z, ← integral_add (f.int.sub' g.int).abs (f.int.sub' g.int)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : g x ≤ f x
  · simp [abs_of_nonneg (sub_nonneg.mpr h),region,Test.ofSet,h]
    ring
  · simp [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),region,Test.ofSet,h]

variable [SigmaFinite (volume : Measure X)] {P : ∀ n, PDF (Fin n → X)} {f : PDF X}

theorem marginal_tests (hc : Contiguous (fun n => (P n).prob) f.prob)
    (hs : ∀ n, Exchangeable (P n).prob) (hk : 0 < k) (w : ℕ → Test (Fin k → X)) :
    Tendsto (fun n => (∫ y, w n y ∂((P n).marginal f k).prob) -
      (∫ y, w n y ∂(f.tensor k).prob)) atTop (𝓝 0) := by
  have h := hc _ (block_vanish f.prob hk w)
  simp_rw [prob_tensor]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop k] with n hn
  exact block_bound f.prob (fun i => (P n).block f (hs n) (slot_inj i)) hk hn (w n)

theorem strong_chaos (hc : Contiguous (fun n => (P n).prob) f.prob)
    (hs : ∀ n, Exchangeable (P n).prob) (hk : 0 < k) :
    Tendsto (fun n => ((P n).marginal f k).dist₁ (f.tensor k)) atTop (𝓝 0) := by
  have h := marginal_tests hc hs hk (fun n => ((P n).marginal f k).region (f.tensor k))
  simp_rw [dist₁_eq]
  simpa only [mul_zero] using h.const_mul 2

end PDF
end KacLandau
end
