import KacLandau.UniformDual
import KacLandau.MasterExistence

/-! # Strong convergence along arbitrary choices of observation times -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

/-- The two-particle space-time bound is common to all terminal times. -/
theorem PairEstimate.along (h : PairEstimate γ T f a)
    (l : -3 ≤ γ) (r : γ ≤ 1) (d : Regular f a)
    (sys : Selected γ T M (f 0) F) (τ : ℕ → ℝ) (ht : ∀ n, τ n ∈ Icc 0 T) :
    ArrayContiguous (fun n => (F n (τ n)).prob) (fun n => (f (τ n)).prob) := by
  refine array_of_dual (μ := fun s => (f s).prob)
    (V := fun s => collisionKernel γ (f s) (a s))
    (u := fun s => score (f s) (a s)) (B := fun s => 1 + 49 * cost γ (f s)) ht ?_ ?_ ?_
  · have w : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 T) :=
      integrableOn_const measure_Ioo_lt_top.ne
    exact Integrable.add w (Integrable.const_mul h.time _)
  · filter_upwards [h.support,h.space] with s ds is hs
    exact collision_control (h.marginal s hs.1) (d.zero_mass hs.1)
      (ae_of_all _ (d.supp hs.1)) (ds hs) ((d.profile hs.1).meas γ) (is hs)
  intro n w
  have p := sys n _ (ht n)
  refine ⟨_,(d.flow (T := τ n) l r n).trace (master_consistent l r n).dense ?_ w (p.dual w)⟩
  filter_upwards [h.support] with s ds hs
  exact tensor_defect γ (f s) (a s) (d.profile hs.1) (ae_of_all _ (d.supp hs.1))
    (ds ⟨hs.1,hs.2.trans_le (ht n).2⟩) n

variable {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {P : ∀ n : ℕ, PDF (Fin n → X)} {q : ℕ → PDF X} {k : ℕ}

theorem array_tests (hc : ArrayContiguous (fun n => (P n).prob) (fun n => (q n).prob))
    (hs : ∀ n, Exchangeable (P n).prob) (hk : 0 < k) (w : ℕ → Test (Fin k → X)) :
    Tendsto (fun n => (∫ y, w n y ∂((P n).marginal (q n) k).prob) -
      (∫ y, w n y ∂((q n).tensor k).prob)) atTop (𝓝 0) := by
  have h := hc (fun n => blockTest (q n).prob (w n) n) (by
    refine squeeze_zero (fun n => integral_nonneg (blockTest _ _ _).nonneg)
      (fun n => block_estimate _ _ _) ?_
    have h : Tendsto (fun n : ℕ => ((n/k:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hk.ne')
    simpa only [Real.sqrt_zero] using (h.const_div_atTop 1).sqrt)
  simp_rw [PDF.prob_tensor]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop k] with n hn
  exact block_bound (q n).prob (fun i => (P n).block _ (hs n) (slot_inj i)) hk hn (w n)

theorem array_strong (hc : ArrayContiguous (fun n => (P n).prob) (fun n => (q n).prob))
    (hs : ∀ n, Exchangeable (P n).prob) (hk : 0 < k) :
    Tendsto (fun n => ((P n).marginal (q n) k).dist₁ ((q n).tensor k)) atTop (𝓝 0) := by
  have h := array_tests hc hs hk
    (fun n => ((P n).marginal (q n) k).region ((q n).tensor k))
  simp_rw [PDF.dist₁_eq]
  simpa only [mul_zero] using h.const_mul 2

end KacLandau
end
