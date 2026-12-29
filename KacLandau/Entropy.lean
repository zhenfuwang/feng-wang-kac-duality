import KacLandau.LogTail
import KacLandau.Empirical
import KacLandau.Contiguity

/-!
# Entropic chaos

A change of density transfers concentration of the information per particle
from the product law. The high-density part uses the maximum principle, and
the low-density part costs an arbitrarily small multiple of the energy.
-/

noncomputable section
open MeasureTheory Finset Filter Real
open scoped Topology
namespace KacLandau

def total {X : Type*} (g : X → ℝ) {n : ℕ} (x : Fin n → X) := ∑ i, g (x i)

namespace PDF
variable {X : Type*} [MeasureSpace X]

def deviation (P : PDF X) (d s : ℝ) :=
  ∫ x, |log (P x) / d - s| ∂P.prob

theorem deviation_nonneg (P : PDF X) (d s : ℝ) : 0 ≤ P.deviation d s :=
  integral_nonneg fun _ => abs_nonneg _

theorem deviation_int {P : PDF X} (hp : Integrable (fun x => log (P x)) P.prob) (d s : ℝ) :
    Integrable (fun x => P x * |log (P x) / d - s|) :=
  P.expect_int.mp (((hp.div_const d).sub' (integrable_const s)).abs)

theorem entropy_le_dev {P : PDF X} (hp : Integrable (fun x => log (P x)) P.prob) (d s : ℝ) :
    |P.entropy / d - s| ≤ P.deviation d s := by
  have h := abs_integral_le_integral_abs (μ := P.prob) (f := fun x => log (P x) / d - s)
  rw [integral_sub (hp.div_const d) (integrable_const _),integral_div,integral_const,
    probReal_univ,one_smul,← entropy_eq] at h
  exact h

theorem info_test_le (P Q : PDF X) (hq : Integrable (fun x => log (Q x)) Q.prob)
    {d : ℝ} (hd : 0 < d) (s : ℝ) :
    ∫ x, infoTest d s P Q x ∂Q.prob ≤ Q.deviation d s + 1/d := by
  rw [Q.expect,deviation,Q.expect]
  have z := integral_mono ((infoTest d s P Q).mul Q.int)
    ((deviation_int hq d s).add (P.int.div_const d)) (P.info_upper Q hd s)
  rw [integral_add' (deviation_int hq d s) (P.int.div_const d), integral_div,P.mass] at z
  exact z

theorem compare_deviation {P Q : PDF X} (hp : Integrable (fun x => log (P x)) P.prob)
    (hq : Integrable (fun x => log (Q x)) Q.prob) (n : ℕ) (hn : 0 < n) {M Z : ℝ}
    (hm : 1 ≤ M) (hz : 1 ≤ Z) (cap : ∀ᵐ x, P x ≤ M^n) (s : ℝ)
    {W : X → ℝ} (hw : Integrable W P.prob) (hw₀ : ∀ x, 0 ≤ W x)
    (hy : Integrable (fun x => exp (-W x))) (mass : ∫ x, exp (-W x) ≤ Z^n) :
    P.deviation n s ≤ (1 + |s| + log M + log Z) * (∫ x, infoTest n s P Q x ∂P.prob) +
      (∫ x, W x ∂P.prob) / n + 1/n + Q.deviation n s + 1/n := by
  let K := 1 + |s| + log M + log Z
  have hK : 1 ≤ K := by unfold K; linarith [abs_nonneg s,log_nonneg hm,log_nonneg hz]
  let Y := fun x => exp (-W x) / Z^n
  have zp : 0 < Z := by linarith
  have np : (0:ℝ) < n := by positivity
  have yi : Integrable Y := hy.div_const _
  have yl : ∫ x, Y x ≤ 1 := by
    unfold Y
    rw [integral_div,div_le_iff₀ (by positivity),one_mul]
    exact mass
  have it := ((infoTest n s P Q).mul P.int).const_mul K
  have iw := (P.expect_int.mp hw).div_const (n:ℝ)
  have r := (((it.add iw).add (yi.div_const n)).add (deviation_int hq n s)).add (Q.int.div_const n)
  have z := integral_mono_ae (deviation_int hp n s) r (by
    filter_upwards [cap] with x hx
    have a : log (P x) / n ≤ log M := by
      rcases (P.nonneg x).eq_or_lt with e | e
      · rw [← e,log_zero,zero_div]; exact log_nonneg hm
      rw [div_le_iff₀ np,mul_comm,← log_pow]
      exact log_le_log e hx
    have b : (log (Y x) + W x)/(n:ℝ) = -log Z := by
      unfold Y
      rw [log_div (exp_pos _).ne' (by positivity), log_exp,log_pow]
      field_simp
      ring
    exact P.info_bound Q np hK (hw₀ x) (show 0 < Y x by unfold Y; positivity) x
      (by unfold K; linarith [log_nonneg hz,neg_le_abs s])
      (by rw [b]; unfold K; linarith [log_nonneg hm,le_abs_self s]))
  have t := (it.add iw).add (yi.div_const n)
  rw [integral_add' (t.add (deviation_int hq n s)) (Q.int.div_const _),
    integral_add' t (deviation_int hq n s),integral_add' (it.add iw) (yi.div_const _),
    integral_add' it iw,integral_const_mul,integral_div,integral_div _ Y,
    integral_div _ Q.val,Q.mass] at z
  unfold deviation
  rw [P.expect,P.expect,P.expect,Q.expect]
  exact z.trans (by unfold K; gcongr)

variable [SigmaFinite (volume : Measure X)] {f : PDF X}

theorem tensor_log (f : PDF X) (n : ℕ) :
    ∀ᵐ x ∂law n f.prob, log (f.tensor n x) = ∑ i, log (f (x i)) := by
  have a : ∀ᵐ x ∂law n f.prob, ∀ i, 0 < f (x i) :=
    ae_all_iff.mpr fun i => (mp_eval f.prob i).quasiMeasurePreserving.ae f.prob_pos
  filter_upwards [a] with x h
  exact log_prod (s := univ) fun i _ => (h i).ne'

theorem tensor_log_int (hf : Integrable (fun x => log (f x)) f.prob) (n : ℕ) :
    Integrable (fun x => log (f.tensor n x)) (f.tensor n).prob := by
  rw [prob_tensor]
  exact (integrable_finsetSum (f := fun i (x : Fin n → X) => log (f (x i))) univ
    fun i _ => (mp_eval f.prob i).integrable_comp_of_integrable hf).congr (EventuallyEq.symm (f.tensor_log n))

theorem tensor_deviation (hf : Integrable (fun x => log (f x)) f.prob) :
    Tendsto (fun n => (f.tensor n).deviation n f.entropy) atTop (𝓝 0) := by
  refine (empirical_L1 hf).congr fun n => ?_
  rw [deviation,prob_tensor,entropy_eq]
  refine integral_congr_ae ?_
  filter_upwards [f.tensor_log n] with x h
  rw [h]
  rfl

variable {P : ∀ n, PDF (Fin n → X)}

theorem info_vanish (hc : Contiguous (fun n => (P n).prob) f.prob)
    (hf : Integrable (fun x => log (f x)) f.prob) :
    Tendsto (fun n => ∫ x, infoTest n f.entropy (P n) (f.tensor n) x ∂(P n).prob)
      atTop (𝓝 0) := by
  apply hc (fun n => infoTest n f.entropy (P n) (f.tensor n))
  have d := (tensor_deviation hf).add (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ))
  rw [add_zero] at d
  refine squeeze_zero' (Eventually.of_forall fun n =>
    integral_nonneg (infoTest _ _ _ _).nonneg) ?_ d
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [prob_tensor] using (P n).info_test_le (f.tensor n) (tensor_log_int hf n)
    (show (0:ℝ) < n by positivity) f.entropy


theorem tensor_exp {W : X → ℝ} {a Z : ℝ} (h : Integrable (fun x => exp (-(a * W x))))
    (hZ : ∫ x, exp (-(a * W x)) ≤ Z) (n : ℕ) :
    Integrable (fun x => exp (-(a * total W x))) (volume : Measure (Fin n → X)) ∧
      (∫ x : Fin n → X, exp (-(a * total W x))) ≤ Z^n := by
  have eq (x : Fin n → X) : exp (-(a * total W x)) = ∏ i, exp (-(a * W (x i))) := by
    rw [← exp_sum, sum_neg_distrib,← mul_sum]; rfl
  simp_rw [eq,volume_pi]
  refine ⟨Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun _ x => exp (-(a * W x))) (fun _ => h),?_⟩
  rw [integral_fintype_prod_eq_pow (fun x => exp (-(a * W x))),Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hZ _

/-- Entropic chaos under a per-particle energy bound and an exponential cap
on the joint densities. `W` will be the squared Euclidean norm. -/
theorem entropic_chaos (hc : Contiguous (fun n => (P n).prob) f.prob)
    (hf : Integrable (fun x => log (f x)) f.prob)
    {W : X → ℝ} (hw : ∀ x, 0 ≤ W x)
    (hG : ∀ a : ℝ, 0 < a → Integrable (fun x => exp (-(a * W x))))
    {M C : ℝ} (hm : 1 ≤ M) (hC : 0 ≤ C)
    (cap : ∀ n, ∀ᵐ x, P n x ≤ M^n)
    (en : ∀ n, Integrable (fun x => total W x) (P n).prob)
    (bound : ∀ n, ∫ x, total W x ∂(P n).prob ≤ C * n) :
    Tendsto (fun n => (P n).entropy / n) atTop (𝓝 f.entropy) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let a := ε / (C + 1)
  have ha : 0 < a := by unfold a; positivity
  have small : a*C < ε := by
    unfold a
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let Z := max 1 (∫ x, exp (-(a * W x)))
  have hz : 1 ≤ Z := le_max_left _ _
  let K := 1 + |f.entropy| + log M + log Z
  have r := tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)
  have l := (((((info_vanish hc hf).const_mul K).add_const (a*C)).add r).add
    (tensor_deviation hf)).add r
  rw [mul_zero,zero_add,add_zero,add_zero,add_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds small),eventually_gt_atTop 0] with n hn np
  have t := tensor_exp (hG a ha) (le_max_right (1:ℝ) _) n
  have nn (x : Fin n → X) : 0 ≤ a * total W x :=
    mul_nonneg ha.le (sum_nonneg fun i _ => hw _)
  have hp := (P n).log_int (one_le_pow₀ hm) (cap n) nn ((en n).const_mul a) t.1
  have h := compare_deviation hp (tensor_log_int hf n) n np hm hz (cap n)
    f.entropy ((en n).const_mul a) nn t.1 t.2
  have z : (∫ x, a * total W x ∂(P n).prob) / n ≤ a*C := by
    rw [integral_const_mul,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound n) ha.le
  rw [Real.dist_eq]
  refine ((entropy_le_dev hp _ _).trans h).trans_lt ?_
  exact lt_of_le_of_lt
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl z) le_rfl) le_rfl) le_rfl) hn

end PDF
end KacLandau
end
