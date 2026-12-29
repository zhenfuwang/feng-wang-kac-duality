import KacLandau.Trace

/-! # Propagation of the moment needed by the Fisher estimates -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace KacLandau

/-- Fatou's lemma with a real-valued limit and an explicit integrability conclusion. -/
theorem integral_limit_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {u : ℕ → X → ℝ} {C : ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (g x)))
    (i : ∀ n, Integrable (u n) μ) (p : ∀ n, 0 ≤ᵐ[μ] u n)
    (b : ∀ n, ∫ x, u n x ∂μ ≤ C) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ C := by
  have nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [h,ae_all_iff.mpr p] with x hx px
    exact ge_of_tendsto' hx px
  have e : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun n => (i n).aemeasurable.ennreal_ofReal)).trans ?_)
    · exact le_of_eq (lintegral_congr_ae (h.mono fun x hx =>
        (ENNReal.tendsto_ofReal hx).liminf_eq.symm))
    refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (i n) (p n)]
    exact ENNReal.ofReal_le_ofReal (b n)
  have j : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (i n).1) h,
      (hasFiniteIntegral_iff_ofReal nn).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal j nn] at e
  exact ⟨j,(ENNReal.ofReal_le_ofReal_iff ((integral_nonneg_of_ae (p 0)).trans (b 0))).mp e⟩

def momentOrder (γ : ℝ) := max 6 (2*γ + 8)

def fisherOrder (γ : ℝ) := max (-γ) (2*γ + 6)

def HighMoment (γ : ℝ) (P : PDF Velocity) :=
  ∃ m : ℝ, momentOrder γ < m ∧ Integrable (br m) P.prob

theorem momentOrder_ge (γ : ℝ) : 6 ≤ momentOrder γ := le_max_left _ _

theorem momentOrder_le {γ : ℝ} (r : γ ≤ 1) : momentOrder γ ≤ 10 :=
  max_le (by norm_num) (by linarith)

theorem br_int_mono {m q : ℝ} {P : PDF Velocity} (i : Integrable (br m) P.prob)
    (e : q ≤ m) : Integrable (br q) P.prob :=
  i.mono' (br_cont q).aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (br_pos q x).le).le.trans (br_mono e x))

theorem HighMoment.int {γ : ℝ} {P : PDF Velocity} (h : HighMoment γ P) :
    Integrable (br (momentOrder γ)) P.prob := by
  obtain ⟨_,e,i⟩ := h
  exact br_int_mono i e.le

def approximateMoment {γ : ℝ} (r : γ ≤ 1) (n : ℕ) : MomentCut where
  q := momentOrder γ / 2 - 1
  d := radius n
  lo := by linarith [momentOrder_ge γ]
  hi := by linarith [momentOrder_le r]
  pos := radius_pos n

theorem moment_limit {γ : ℝ} (r : γ ≤ 1) (v) :
    Tendsto (fun n => size v * (approximateMoment r n).F v)
      atTop (𝓝 (br (momentOrder γ) v)) := by
  have a := ((radius_lim.mul_const (size v)).const_add 1)
  rw [zero_mul,add_zero] at a
  have b := tendsto_const_nhds (x := size v) (f := atTop (α := ℕ)) |>.div a one_ne_zero
  rw [div_one] at b
  have k := (b.rpow_const (p := momentOrder γ / 2 - 1) (Or.inl (size_pos _).ne')).const_mul (size v)
  rw [Real.rpow_sub_one (size_pos v).ne',mul_div_cancel₀ _ (size_pos v).ne'] at k
  exact k

/-- Only the second moment and the family of cut inequalities are needed
to pass to the full moment, regardless of the topology of the initial trace. -/
structure CutControl (γ M : ℝ) (f : Curve) : Prop where
  upper : γ ≤ 1
  one : 1 ≤ M
  normal : ∀ t, 0 ≤ t → NormalEnergy (f t)
  cut_bound : ∀ c : MomentCut, ∀ {t : ℝ}, 0 ≤ t →
    (∫ v, c.W v ∂(f t).prob) ≤ Real.exp (momentRate M * t) * ∫ v, c.W v ∂(f 0).prob

theorem CutControl.moment {f : Curve} {γ M t : ℝ}
    (h : CutControl γ M f) (ht : 0 ≤ t)
    (i : Integrable (br (momentOrder γ)) (f 0).prob) :
    Integrable (br (momentOrder γ)) (f t).prob ∧
      (∫ v, br (momentOrder γ) v ∂(f t).prob) ≤
        5 * Real.exp (momentRate M * t) * ∫ v, br (momentOrder γ) v ∂(f 0).prob := by
  let u (n) (x) := size x * (approximateMoment h.upper n).F x
  have j (c : MomentCut) : Integrable (fun x => size x * c.F x) (f t).prob := by
    refine ((c.W_int (h.normal t ht)).const_mul 5).mono'
      (growth_size.mul c.growth_F).cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_pos (size_pos x) (c.F_pos x)).le]
    exact (c.value_bounds (size_ge _)).2
  refine integral_limit_bound (u := u) (ae_of_all _ (moment_limit h.upper))
    (fun n => j _) (fun _ => ae_of_all _ fun x => mul_nonneg (size_pos x).le
      (MomentCut.F_pos _ _).le) ?_
  intro n
  let c := approximateMoment h.upper n
  have k : ∀ v, c.W v ≤ br (momentOrder γ) v := by
    have z : 2 * (c.q+1) = momentOrder γ := by unfold c approximateMoment; dsimp; ring
    intro v
    exact (c.W_high v).trans_eq (by rw [z])
  calc
    _ ≤ ∫ v, 5 * c.W v ∂(f t).prob := integral_mono (j c)
      ((c.W_int (h.normal _ ht)).const_mul _) (fun v => (c.value_bounds (size_ge v)).2)
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h.cut_bound c ht).trans
        (mul_le_mul_of_nonneg_left (integral_mono (c.W_int (h.normal _ le_rfl)) i k)
          (Real.exp_pos _).le)) (by norm_num)

structure MomentBound (γ T : ℝ) (f : Curve) (L : ℝ) : Prop where
  one : 1 ≤ L
  int : ∀ t ∈ Icc 0 T, Integrable (br (momentOrder γ)) (f t).prob
  bound : ∀ t ∈ Icc 0 T, (∫ v, br (momentOrder γ) v ∂(f t).prob) ≤ L

theorem CutControl.moments {f : Curve} {γ M : ℝ}
    (h : CutControl γ M f) (i : Integrable (br (momentOrder γ)) (f 0).prob) (T : ℝ) :
    ∃ L, MomentBound γ T f L := by
  refine ⟨max 1 (5 * Real.exp (momentRate M * T) * ∫ v, br (momentOrder γ) v ∂(f 0).prob),
    le_max_left _ _,fun t ht => (h.moment ht.1 i).1,fun t ht => ?_⟩
  refine (h.moment ht.1 i).2.trans (le_trans ?_ (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (momentRate_nn (zero_le_one.trans h.one))))
    (by norm_num)) (integral_nonneg fun _ => (br_pos _ _).le)

theorem Reference.moments {f : Curve} {a : ScalarField} {γ : ℝ}
    (h : Reference γ f a) (i : Integrable (br (momentOrder γ)) (f 0).prob) (T : ℝ) :
    ∃ L, MomentBound γ T f L := by
  obtain ⟨M,k,b⟩ := h.cap
  have q : CutControl γ M f := ⟨h.upper,k,h.normal,fun c _ ht => h.cut_bound c ht b⟩
  exact q.moments i T

end KacLandau
end
