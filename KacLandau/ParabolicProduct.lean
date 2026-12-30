import KacLandau.ParabolicConvergence
import KacLandau.Strong

/-! # Strong convergence for the smooth Gaussian approximations of product data -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Appendix
open Barrier Parabolic

variable {n : ℕ} {P Q R : PDF (Config n)} {γ M : ℝ}

private theorem distance_triangle (P Q R : PDF (Config n)) :
    P.dist₁ R ≤ P.dist₁ Q + Q.dist₁ R := by
  unfold PDF.dist₁
  rw [← integral_add (P.int.sub' Q.int).abs (Q.int.sub' R.int).abs]
  exact integral_mono (P.int.sub' R.int).abs
    ((P.int.sub' Q.int).abs.add (Q.int.sub' R.int).abs) (fun _ => abs_sub_le _ _ _)

private theorem distance_square (p : ∀ x, P x ≤ M) (q : ∀ x, Q x ≤ M) :
    Parabolic.delta P Q ≤ M * P.dist₁ Q := by
  rw [PDF.dist₁,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((P.int.sub' Q.int).abs.const_mul M) (ae_of_all _ fun x => ?_)
  have b := abs_le.mpr (show -M ≤ P x - Q x ∧ P x - Q x ≤ M by
    constructor <;> linarith [p x,q x,P.nonneg x,Q.nonneg x])
  simpa only [← sq,sq_abs] using mul_le_mul_of_nonneg_right b (abs_nonneg (P x - Q x))

theorem strong_product_viscosity (lo : -3 ≤ γ) (hi : γ ≤ 1) (P : PDF Velocity)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (Q : ℕ → PDF Velocity) (F : ℝ → ℝ → PDF (Config n)) (G : ℝ → PDF (Config n)),
      InitialApproximation P M Q ∧
      (∀ ε > 0, (∀ t x, F ε t x ≤ initialCap M ^ n) ∧
        (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T
          ((Q ⌊ε⁻¹⌋₊).tensor n) (F ε)) ∧
        (∃ V, Strong (initialCap M ^ n) (F ε) V ∧ Trace ((Q ⌊ε⁻¹⌋₊).tensor n) V ∧
          Powers (regularized γ ε cutoffProfile n) V) ∧
        ∃ c A : ℝ, 0 < c ∧ ∀ t ≥ 0, ∀ᵐ x,
          c * Heat.K (1+2*ε*t) x ≤ F ε t x ∧ F ε t x ≤ A * Heat.K (1+2*ε*t) x) ∧
      ∀ T > 0, UniqueIntegrated (landauMaster γ n) T (P.tensor n) G ∧
        TendstoUniformlyOn (fun ε t => ∫ x, (F ε t x - G t x)^2)
          (fun _ => 0) (𝓝[>] 0) (Icc 0 T) ∧
        TendstoUniformlyOn (fun ε t => ∫ x, |F ε t x - G t x|)
          (fun _ => 0) (𝓝[>] 0) (Icc 0 T) := by
  obtain ⟨Q,h,_⟩ := initial_regularization P m b
  let j (ε : ℝ) := ⌊ε⁻¹⌋₊
  let R := fun ε => (Q (j ε)).tensor n
  let B := initialCap M ^ n
  have p : 0 < B := pow_pos (initialCap_pos m) n
  have k : M ≤ initialCap M := by unfold initialCap; linarith [Equilibrium.cap_one]
  obtain ⟨U,G,u,g,_,w⟩ := strong_viscosity_limit lo hi p
    (pdf_tensor_cap (b.mono fun _ hx => hx.trans k) n)
  have a (ε : ℝ) : ∃ Y : ℝ → PDF (Config n), 0 < ε →
      (∀ t x, Y t x ≤ B) ∧
      (∀ T > 0, IntegratedWeak (regularized γ ε cutoffProfile n) T (R ε) Y) ∧
      (∃ V, Strong B Y V ∧ Trace (R ε) V ∧ Powers (regularized γ ε cutoffProfile n) V) ∧
      (∃ c A : ℝ, 0 < c ∧ ∀ t ≥ 0, ∀ᵐ x,
        c * Heat.K (1+2*ε*t) x ≤ Y t x ∧ Y t x ≤ A * Heat.K (1+2*ε*t) x) ∧
      ∀ t, (Y t).dist₁ (U ε t) ≤ 2 * lOne ((R ε).val - (P.tensor n).val) := by
    by_cases e : 0 < ε
    swap
    · exact ⟨U ε,fun r => (e r).elim⟩
    obtain ⟨s⟩ := Scheme.Start.exists_of_cap (P := R ε) p (ae_of_all _ (h.tensor_cap (j ε) n))
    have d := ViscousWalk.consistent γ e profile_truncation n lo hi
    choose Y l using ViscousWalk.exists_limit s
      (ViscousWalk.reversible γ e profile_truncation n) d
    obtain ⟨V,v⟩ := strong d.dense l
    refine ⟨Y,fun _ => ⟨fun t => (l t).cap,
      fun _ q => (integrated_iff q (fun φ r z => (d φ r z).int')).mpr (d.weak l),
      ⟨V,v,trace d.dense l v,v.powers (regularized_core γ e profile_smooth profile_zero n)
        (fun _ => d.weak l)⟩,?_,?_⟩⟩
    · obtain ⟨c,A,cp,z⟩ := h.tensor_gaussian (j ε) n
      refine ⟨c,A,cp,fun t ht => ?_⟩
      simpa only [ViscousWalk.spread,ViscousWalk.width,max_eq_left ht] using
        ViscousWalk.sandwich e profile_truncation lo hi (ae_of_all _ z) ht (l t)
    · intro t
      let S := ViscousWalk.walk γ e profile_truncation n
      rw [PDF.dist₁_eq,← (l t).dual,← (u ε e).2.2.2]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (S.diff (R ε).int (P.tensor n).int _ _)) (by norm_num)
  choose F y using a
  refine ⟨Q,F,G,h,fun ε e => ⟨(y ε e).1,(y ε e).2.1,(y ε e).2.2.1,
    (y ε e).2.2.2.1⟩,fun T q => ⟨(w T q).1,?_⟩⟩
  have small : Tendsto j (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have z : Tendsto (fun ε => 2 * lOne ((R ε).val - (P.tensor n).val)) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [mul_zero,R,Function.comp_apply] using ((h.tensor_lOne n).comp small).const_mul 2
  have r : TendstoUniformlyOn (fun ε t => (F ε t).dist₁ (G t)) (fun _ => 0) (𝓝[>] 0) (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hd
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w T q).2.2 _ (half_pos hd),
      z.eventually (gt_mem_nhds (half_pos hd)), self_mem_nhdsWithin] with ε v o e
    intro t ht
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (PDF.dist₁_nonneg _ _)]
    have i := v t ht
    rw [Real.dist_eq,zero_sub,abs_neg] at i
    exact (distance_triangle _ (U ε t) _).trans_lt
      ((add_lt_add (((y ε e).2.2.2.2 t).trans_lt o) ((le_abs_self _).trans_lt i)).trans_eq
        (add_halves _))
  refine ⟨?_,r⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hd
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp r _ (div_pos hd p),
    self_mem_nhdsWithin] with ε v e
  intro t ht
  have i := v t ht
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (PDF.dist₁_nonneg _ _),lt_div_iff₀ p,mul_comm] at i
  rw [Real.dist_eq,zero_sub,abs_neg]
  change |Parabolic.delta (F ε t) (G t)| < δ
  rw [abs_of_nonneg (delta_nn _ _)]
  exact (distance_square ((y ε e).1 t) (g t)).trans_lt i

end KacLandau.Appendix
end
