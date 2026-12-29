import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Backward propagation of vanishing expectations

We only use a fixed integer moment at a time. First take the many-particle
limit in the logarithmic inequality and only then increase the moment.
This removes any need for uniform tail estimates near the initial time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

/-- Hypotheses for the scalar backward argument. In particular the
remainder need only vanish at almost every interior time. A corner is allowed
at one point depending on n, so that each path can stop at a different time. -/
structure Backward (a b : ℝ) (B : ℝ → ℝ) (E : ℕ → ℝ → ℝ) : Prop where
  le : a ≤ b
  integrable : IntegrableOn B (Ioo a b)
  cont : ∀ n, ContinuousOn (E n) (Icc a b)
  pos : ∀ n t, t ∈ Icc a b → 0 ≤ E n t
  diff : ∀ n, ∃ s : ℝ, ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ (E n) t
  crude : ∀ n, ∀ᵐ t, t ∈ Ioo a b → |deriv (E n) t| ≤ 64 * B t
  estimate : ∀ᵐ t, t ∈ Ioo a b → ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ n p : ℕ, 0 < p → |deriv (E n) t| ≤
      16 * p * (B t * (E n t + (1/4:ℝ)^p) + r n)

namespace Backward

variable {a b : ℝ} {B : ℝ → ℝ} {E : ℕ → ℝ → ℝ}

theorem sub (h : Backward a b B E) {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    Backward c d B E where
  le := hcd
  integrable := h.integrable.mono_set (Ioo_subset_Ioo hc hd)
  cont n := (h.cont n).mono (Icc_subset_Icc hc hd)
  pos n t ht := h.pos n t (Icc_subset_Icc hc hd ht)
  diff n := (h.diff n).imp fun _ d t ht => d t (Ioo_subset_Ioo hc hd ht)
  crude n := (h.crude n).mono fun _ h' ht => h' (Ioo_subset_Ioo hc hd ht)
  estimate := h.estimate.mono fun _ h' ht => h' (Ioo_subset_Ioo hc hd ht)

theorem nonneg (h : Backward a b B E) : ∀ᵐ t, t ∈ Ioo a b → 0 ≤ B t := by
  filter_upwards [h.crude 0] with t h0 ht
  linarith [abs_nonneg (deriv (E 0) t),h0 ht]

theorem interval (h : Backward a b B E) : IntervalIntegrable B volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).mpr h.integrable

theorem ae_ne (s : ℝ) : ∀ᵐ t, t ≠ s := by
  rw [ae_iff]
  simp

theorem ftc {s : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ∀ t ∈ Ioo a b, t ≠ s → DifferentiableAt ℝ f t)
    (i : IntervalIntegrable (deriv f) volume a b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  by_cases z : s ∈ Ioo a b
  · have l : IntervalIntegrable (deriv f) volume a s := i.mono_set (by
      rw [uIcc_of_le z.1.le,uIcc_of_le h]; exact Icc_subset_Icc_right z.2.le)
    have r : IntervalIntegrable (deriv f) volume s b := i.mono_set (by
      rw [uIcc_of_le z.2.le,uIcc_of_le h]; exact Icc_subset_Icc_left z.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals l r,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le z.1.le
        (c.mono (Icc_subset_Icc_right z.2.le))
        (fun t ht => (d t ⟨ht.1,ht.2.trans z.2⟩ ht.2.ne).hasDerivAt) l,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le z.2.le
        (c.mono (Icc_subset_Icc_left z.1.le))
        (fun t ht => (d t ⟨z.1.trans ht.1,ht.2⟩ ht.1.ne').hasDerivAt) r]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h c
    (fun t ht => (d t ht (fun e => z (e ▸ ht))).hasDerivAt) i

private theorem integral_bound (h : Backward a b B E) {p : ℕ} (hp : 0 < p)
    (ht : Tendsto (fun n => E n b) atTop (𝓝 0)) {ε : ℝ}
    (he : (p:ℝ) * (Real.log (1/4) + 16 * ∫ t in a..b, B t) < ε) :
    ∀ᶠ n in atTop, Real.log (E n a + (1/4:ℝ)^p) < ε := by
  let δ := (1/4:ℝ)^p
  have hd : 0 < δ := by unfold δ; positivity
  let L := fun n t => Real.log (E n t + δ)
  let k := 16 * (p:ℝ)
  have hk : 0 ≤ k := by unfold k; positivity
  let R := fun n t => max (-deriv (L n) t - k * B t) 0
  let m := volume.restrict (Ioo a b)
  have ip : ∀ᵐ t ∂m, t ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  choose s ds using h.diff
  have ne : ∀ᵐ t ∂m, ∀ n, t ≠ s n := ae_restrict_of_ae (ae_all_iff.mpr fun n => ae_ne _)
  have dL (n t) (hx : t ∈ Ioo a b) (hts : t ≠ s n) :
      HasDerivAt (L n) (deriv (E n) t / (E n t + δ)) t :=
    ((ds n t hx hts).hasDerivAt.add_const δ).log
      (add_pos_of_nonneg_of_pos (h.pos n t (Ioo_subset_Icc_self hx)) hd).ne'
  have crude (n) : ∀ᵐ t ∂m, ‖deriv (L n) t‖ ≤ (64 / δ) * B t := by
    filter_upwards [ip,ae_restrict_of_ae (h.crude n),ne] with t hx bd ts
    have z := h.pos n t (Ioo_subset_Icc_self hx)
    rw [Real.norm_eq_abs,(dL n t hx (ts n)).deriv,abs_div,abs_of_pos (by linarith : 0 < E n t + δ)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hd (le_add_of_nonneg_left z)).trans
      (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (bd hx) hd.le)
  have hb := h.integrable.integrable.const_mul (64 / δ)
  have di (n) : Integrable (deriv (L n)) m :=
    hb.mono' (measurable_deriv _).aestronglyMeasurable (crude n)
  have ri (n) : Integrable (R n) m :=
    ((di n).neg.sub (h.integrable.integrable.const_mul k)).sup (integrable_zero ..)
  have lim : Tendsto (fun n => ∫ t, R n t ∂m) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := m)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (ri n).aestronglyMeasurable) hb
      (fun n => ?_) ?_
    · filter_upwards [ip,crude n,ae_restrict_of_ae h.nonneg] with t hx hc hn
      have t₀ := mul_nonneg hk (hn hx)
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ R n t from le_max_right _ _)]
      rw [Real.norm_eq_abs] at hc
      exact max_le (by linarith [neg_le_abs (deriv (L n) t)])
        ((abs_nonneg _).trans hc)
    · filter_upwards [ip,ae_restrict_of_ae h.estimate,ne] with t hx ht' ts
      obtain ⟨r,hr,est⟩ := ht' hx
      have hrl : Tendsto (fun n => k * |r n| / δ) atTop (𝓝 0) := by
        simpa using (hr.abs.const_mul k).div_const δ
      refine squeeze_zero' (Eventually.of_forall fun n => le_max_right _ _) ?_ hrl
      refine Eventually.of_forall fun n => ?_
      have e := h.pos n t (Ioo_subset_Icc_self hx)
      have v : 0 < E n t + δ := by linarith
      have u : |deriv (E n) t| ≤ k * (B t * (E n t + δ) + r n) := est n p hp
      have d : k * |r n| / (E n t + δ) ≤ k * |r n| / δ :=
        div_le_div_of_nonneg_left (by positivity) hd (by linarith)
      refine max_le (le_trans ?_ d) (by positivity)
      rw [(dL n t hx (ts n)).deriv, ← neg_div, sub_le_iff_le_add,
        div_le_iff₀ v, add_mul, div_mul_cancel₀ _ v.ne']
      linarith [neg_le_abs (deriv (E n) t), mul_le_mul_of_nonneg_left (le_abs_self (r n)) hk]
  have step (n) : L n a ≤ L n b + k * (∫ t in a..b, B t) + ∫ t, R n t ∂m := by
    have lc : ContinuousOn (L n) (Icc a b) :=
      ((h.cont n).add continuousOn_const).log fun t hx =>
        (add_pos_of_nonneg_of_pos (h.pos n t hx) hd).ne'
    have ft := ftc (s := s n) h.le lc (fun t hx ht => (dL n t hx ht).differentiableAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).mpr (di n))
    have bd := integral_mono ((di n).neg.sub (h.integrable.integrable.const_mul k))
      (ri n) (fun t => le_max_left _ _)
    rw [integral_sub' (di n).neg (h.integrable.integrable.const_mul k),integral_neg',
      integral_const_mul] at bd
    rw [intervalIntegral.integral_of_le h.le,← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo] at ft ⊢
    unfold m at bd ⊢
    linarith
  have lt : Tendsto (fun n => L n b) atTop (𝓝 (Real.log δ)) := by
    have v := ht.add_const δ
    rw [zero_add] at v
    exact v.log hd.ne'
  have v := (lt.add_const (k * ∫ t in a..b, B t)).add lim
  have u : Real.log δ + k * (∫ t in a..b, B t) + 0 < ε := by
    unfold δ k
    rw [Real.log_pow]
    linarith
  filter_upwards [v.eventually (gt_mem_nhds u)] with n hn
  exact (step n).trans_lt hn


theorem short (h : Backward a b B E)
    (small : Real.log (1/4) + 16 * (∫ t in a..b, B t) < 0)
    (ht : Tendsto (fun n => E n b) atTop (𝓝 0)) :
    Tendsto (fun n => E n a) atTop (𝓝 0) := by
  have he (n) := h.pos n a (left_mem_Icc.mpr h.le)
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n =>
    hx.trans_le (he n), fun x hx => ?_⟩
  have d := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg small
  obtain ⟨p,hp,hp'⟩ := ((d.eventually (eventually_lt_atBot (Real.log x))).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [h.integral_bound hp' ht hp] with n hn
  have g : 0 < E n a + (1/4:ℝ)^p := add_pos_of_nonneg_of_pos (he n) (by positivity)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
    ((Real.log_lt_log_iff g hx).mp hn)

/-- Arbitrarily long intervals follow by cutting at levels of the primitive
of `B`. There is no upper bound on its total integral. -/
theorem propagate (h : Backward a b B E) (ht : Tendsto (fun n => E n b) atTop (𝓝 0)) :
    Tendsto (fun n => E n a) atTop (𝓝 0) := by
  let r := -Real.log (1/4) / 32
  have hr : 0 < r := div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by norm_num)
  have small (d : ℝ) (hd : d ≤ r) : Real.log (1/4) + 16 * d < 0 := by
    unfold r at hd hr
    linarith
  have aux (k : ℕ) (a b : ℝ) (h : Backward a b B E)
      (hk : (∫ t in a..b, B t) ≤ k*r) (ht : Tendsto (fun n => E n b) atTop (𝓝 0)) :
      Tendsto (fun n => E n a) atTop (𝓝 0) := by
    induction k generalizing a b with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hk
      exact h.short (small _ (hk.trans hr.le)) ht
    | succ k ih =>
      rcases le_total (∫ t in a..b, B t) r with s | s
      · exact h.short (small _ s) ht
      have c := intervalIntegral.continuousOn_primitive_interval' h.interval
        (left_mem_uIcc (a := a) (b := b))
      rw [uIcc_of_le h.le] at c
      obtain ⟨m,hm,eq⟩ := intermediate_value_Icc h.le c
        (show r ∈ Icc (∫ t in a..a, B t) (∫ t in a..b, B t) from ⟨by simpa using hr.le,s⟩)
      have ha := h.sub le_rfl hm.1 hm.2
      have hb := h.sub hm.1 hm.2 le_rfl
      apply ha.short (small _ eq.le)
      apply ih m b hb _ ht
      have q := intervalIntegral.integral_add_adjacent_intervals ha.interval hb.interval
      push_cast at hk
      dsimp at eq
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((∫ t in a..b, B t) / r)
  exact aux k a b h (le_of_lt ((div_lt_iff₀ hr).mp hk)) ht

end Backward
end KacLandau
end
