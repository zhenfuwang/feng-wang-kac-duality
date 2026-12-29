import KacLandau.Coupling
import KacLandau.Strong

/-! # From L¹ convergence and equal kinetic energies to W₂ convergence -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KacLandau.PDF

variable {X : Type*} [MeasureSpace X]

def part (p : X → ℝ) : Measure X := volume.withDensity (fun x => ENNReal.ofReal (p x))

theorem split_law (P : PDF X) {p : X → ℝ} (m : Measurable p)
    (h : ∀ x, p x ∈ Icc 0 (P x)) :
    part p + part (fun x => P x - p x) = P.prob := by
  unfold part prob
  rw [← withDensity_add_left m.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (h x).1 (sub_nonneg.mpr (h x).2),add_sub_cancel]

theorem transport_le (P Q : PDF X)
    {c : X × X → ℝ} {W : X → ℝ} (hc : Measurable c) (h₀ : ∀ z, 0 ≤ c z)
    (hd : ∀ x, c (x,x) = 0) (hW : ∀ z, c z ≤ 2 * (W z.1 + W z.2))
    (hi : Integrable W P.prob) (hj : Integrable W Q.prob)
    (eq : ∫ x, W x ∂P.prob = ∫ x, W x ∂Q.prob) :
    transport c P.prob Q.prob ≤ √(4 * ∫ x, (Q x - min (P x) (Q x)) * W x) := by
  have m := P.meas.min Q.meas
  have b (x) := le_min (P.nonneg x) (Q.nonneg x)
  have l := P.split_law m fun x => ⟨b x,min_le_left _ _⟩
  have r := Q.split_law m fun x => ⟨b x,min_le_right _ _⟩
  refine (transport_overlap l r hc h₀ hd hW hi hj eq).trans_eq ?_
  have q : Measurable (fun x => Q x - min (P x) (Q x)) := Q.meas.sub m
  rw [part,integral_withDensity_eq_integral_toReal_smul q.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_right _ _)),smul_eq_mul]

theorem rem_energy_bound (P Q : PDF X) {W : X → ℝ}
    (hw : ∀ x, 0 ≤ W x) (hj : Integrable W Q.prob) (L : ℕ) :
    ∫ x, (Q x - min (P x) (Q x)) * W x ≤
      L * P.dist₁ Q + ∫ x, (W x - min (W x) L) ∂Q.prob := by
  have f : Integrable (fun x => L * |P x - Q x|) :=
    (P.int.sub' Q.int).abs.const_mul _
  have g := Q.expect_int.mp (hj.sub' (show Integrable (fun x => min (W x) (L:ℝ)) Q.prob from
    hj.inf (integrable_const _)))
  rw [Q.expect,dist₁, ← integral_const_mul, ← integral_add f g]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hw x)) (f.add g) ?_
  refine ae_of_all _ fun x => ?_
  have q := Q.nonneg x
  have p := P.nonneg x
  have a : Q x - min (P x) (Q x) ≤ |P x - Q x| := by
    rcases le_total (P x) (Q x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [min_eq_right h,sub_self]; exact abs_nonneg _
  have z := mul_le_mul a (min_le_right (W x) (L:ℝ))
    (le_min (hw x) (Nat.cast_nonneg L)) (abs_nonneg _)
  have zz := mul_nonneg (le_min p q) (sub_nonneg.mpr (min_le_left (W x) (L:ℝ)))
  linarith

theorem rem_energy_lim (P : ℕ → PDF X) (Q : PDF X) {W : X → ℝ}
    (hw : ∀ x, 0 ≤ W x) (hj : Integrable W Q.prob)
    (lim : Tendsto (fun n => (P n).dist₁ Q) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (Q x - min (P n x) (Q x)) * W x) atTop (𝓝 0) := by
  have d : Tendsto (fun L : ℕ => ∫ x, W x - min (W x) L ∂Q.prob) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := Q.prob)]
    refine tendsto_integral_of_dominated_convergence _
      (fun L => (hj.sub' (show Integrable (fun x => min (W x) (L:ℝ)) Q.prob from
        hj.inf (integrable_const _))).aestronglyMeasurable) hj ?_ ?_
    · exact fun L => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
        exact sub_le_self _ (le_min (hw x) (Nat.cast_nonneg _))
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W x))] with L h
      simp [min_eq_left h]
  refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun n =>
    hz.trans_le (integral_nonneg fun x => mul_nonneg
      (sub_nonneg.mpr (min_le_right _ _)) (hw x)), fun ε he => ?_⟩
  obtain ⟨L,hL⟩ := (d.eventually (gt_mem_nhds (half_pos he))).exists
  have a := lim.const_mul (L:ℝ)
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (half_pos he))] with n hn
  exact ((P n).rem_energy_bound Q hw hj L).trans_lt (by linarith)

theorem transport_lim {P : ℕ → PDF X} {Q : PDF X}
    {c : X × X → ℝ} {W : X → ℝ} (hc : Measurable c) (h₀ : ∀ z, 0 ≤ c z)
    (hd : ∀ x, c (x,x) = 0) (hW : ∀ z, c z ≤ 2 * (W z.1 + W z.2))
    (hw : ∀ x, 0 ≤ W x) (hj : Integrable W Q.prob)
    (eq : ∀ᶠ n in atTop, Integrable W (P n).prob ∧
      ∫ x, W x ∂(P n).prob = ∫ x, W x ∂Q.prob)
    (lim : Tendsto (fun n => (P n).dist₁ Q) atTop (𝓝 0)) :
    Tendsto (fun n => transport c (P n).prob Q.prob) atTop (𝓝 0) := by
  have t := ((rem_energy_lim P Q hw hj lim).const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ t
  filter_upwards [eq] with n h
  exact (P n).transport_le Q hc h₀ hd hW h.1 hj h.2

end KacLandau.PDF
end
