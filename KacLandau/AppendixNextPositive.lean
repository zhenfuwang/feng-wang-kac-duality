import KacLandau.AppendixNextProduction

/-! # Localized entropy identity in time at fixed regularization -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

open Barrier.Entropy
variable {M γ T δ a : ℝ} {u : ℝ → Config n → ℝ} {W : Label n → Config n → ℝ}
variable {k : ℕ}

variable {C K : ℝ}

structure Positive (γ M T : ℝ) (u : ℝ → Config n → ℝ) : Prop extends Dynamics γ M T u where
  posVal : ∀ t x, 0 ≤ u t x

theorem positive {P : PDF (Config n)} {G : ℝ → PDF (Config n)}
    (g : IntegratedWeak (landauMaster γ n) T P G) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (p : 0 < T) : ∃ M, Positive γ M T (fun t => (G t).val) := by
  obtain ⟨M,r,b⟩ := g.cap p
  refine ⟨M,⟨r,fun t => (G t).int,?_,?_,?_,?_⟩,fun t => (G t).nonneg⟩
  · intro t ht
    exact (b t ht).mono fun x hx => by rwa [abs_of_nonneg ((G t).nonneg x)]
  · intro t
    simp only [lOne,abs_of_nonneg ((G t).nonneg _),(G t).mass]; norm_num
  · intro φ i
    simpa only [PDF.expect] using weak_pairing (F := G) (fun _ d k => g.cont d k) r b i
  intro φ d k t ht
  have z := (integrated_iff p (fun φ v k => (master_consistent lo hi n φ v k).int')).mp g
  simpa only [PDF.expect] using ((z.equation φ d k).2 t ht).2

def H (χ f : Config n → ℝ) (x : Config n) := χ x ^ 2 * (f x * log (f x))
def fluxH (l : Label n) (m : ℕ) (δ : ℝ) (χ w f : Config n → ℝ) (x : Config n) :=
  probeH χ (reg m δ f) x * heat l m w f x

theorem reg_pos (h : Positive γ M T u) (p : 0 < δ) (t : ℝ) (x : Config n) :
    0 < reg m δ (u t) x := add_pos_of_nonneg_of_pos (Root.nn m (h.posVal t) x) p

theorem reg_time (h : Positive γ M T u) (δ : ℝ) (x : Config n) :
    ContinuousOn (fun t => reg m δ (u t) x) (Icc 0 T) :=
  (moll_time m h.toDynamics x).add continuousOn_const

theorem H_int (c : Continuous χ) (t : HasCompactSupport χ) (d : Continuous f) :
    Integrable (H χ f) :=
  ((c.pow 2).mul (Real.continuous_mul_log.comp d)).integrable_of_hasCompactSupport
    (sq_compact t).mul_right

theorem H_time (h : Positive γ M T u) (_v : Constants M δ a C K)
    (c : Continuous χ) (t : HasCompactSupport χ) :
    ContinuousOn (fun s => ∫ x, H χ (reg m δ (u s)) x) (Icc 0 T) := by
  obtain ⟨A,b⟩ := (isCompact_Icc (a := δ) (b := M+δ)).bddAbove_image
    Real.continuous_mul_log.norm.continuousOn
  refine continuousOn_of_dominated
    (fun s _ => (H_int c t (reg_diff m δ (h.int s)).continuous).1)
    (fun s hs => ae_of_all _ fun x => ?_)
    (((c.pow 2).integrable_of_hasCompactSupport (sq_compact t)).mul_const A)
    (ae_of_all _ fun x => continuousOn_const.mul
      (Real.continuous_mul_log.comp_continuousOn (reg_time m h δ x)))
  rw [H,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (b (mem_image_of_mem _ (reg_range m δ (h.int s) (h.posVal s) (h.cap s hs) x))) (sq_nonneg _)

theorem fluxH_int (h : Positive γ M T u) (p : 0 < δ)
    (b : Patch l χ w) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (t : ℝ) :
    Integrable (fluxH l m δ χ w (u t)) :=
  ((probeH_diff c (reg_diff m δ (h.int t)) (reg_pos m h p t)).continuous.mul
    (heat_cont l m b.diff.continuous b.compact (h.int t))).integrable_of_hasCompactSupport
    (sq_compact k).mul_right.mul_right

theorem fluxH_dom (h : Positive γ M T u) (v : Constants M δ a C K)
    (b : Patch l χ w) (c : Continuous χ) (k : HasCompactSupport χ) :
    ∃ B : Config n → ℝ, Integrable B ∧
      ∀ t ∈ Icc 0 T, ∀ x, ‖fluxH l m δ χ w (u t) x‖ ≤ B x := by
  obtain ⟨L,p,y⟩ := trans_bound m n
  obtain ⟨D',d⟩ := b.compact.exists_bound_of_continuous b.diff.continuous
  have q := (norm_nonneg _).trans (d 0)
  let R (x) := L * (‖rel l x‖ + ‖rel l x‖ ^ 2)
  have r : Continuous R := by unfold R; fun_prop
  refine ⟨fun x => (χ x ^ 2*K)*(2*(D'*R x)),
    (((c.pow 2).mul continuous_const).mul
      (continuous_const.mul (continuous_const.mul r))).integrable_of_hasCompactSupport
        (sq_compact k).mul_right.mul_right,fun t ht x => ?_⟩
  have e : ‖heat l m w (u t) x‖ ≤ 2*(D'*R x) := by
    have i := moll_mul_int (h.int t) b.diff.continuous b.compact
    have z : 0 ≤ R x := by unfold R; positivity
    rw [heat,curvature_repr l m i,norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ((integral_mono (trans_int l m i x).abs
        ((h.int t).abs.mul_const (D'*R x)) (fun z => ?_)).trans ?_)
    · dsimp only
      rw [abs_mul,abs_mul,mul_comm |w z|,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by simpa using d z)
        (y l x z) (abs_nonneg _) q) (abs_nonneg _)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.mass t) (by positivity)
  rw [fluxH,probeH,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),norm_eq_abs (D _)]
  have := v.p
  exact mul_le_mul (mul_le_mul_of_nonneg_left (v.bounds _
    (reg_range m δ (h.int t) (h.posVal t) (h.cap t ht) x)).2.2
    (sq_nonneg _)) e (norm_nonneg _) (by positivity)

theorem fluxH_time (h : Positive γ M T u) (v : Constants M δ a C K)
    (b : Patch l χ w) (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) :
    ContinuousOn (fun t => ∫ x, fluxH l m δ χ w (u t) x) (Icc 0 T) := by
  obtain ⟨B,i,r⟩ := fluxH_dom l m h v b c.continuous k
  exact continuousOn_of_dominated (fun t _ => (fluxH_int l m h v.d b c k t).1)
    (fun t ht => ae_of_all _ (r t ht)) i (ae_of_all _ fun x =>
      (continuousOn_const.mul (continuousOn_const.add ((reg_time m h δ x).log
        (fun s _ => (reg_pos m h v.d s x).ne')))).mul (heat_time l m h.toDynamics b x))

theorem dynH (h : Positive γ M T u) (p : 0 < δ) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Config n) :
    HasDerivAt (fun s => H χ (reg m δ (u s)) x) (∑ l, fluxH l m δ χ (W l) (u t) x) t := by
  by_cases e : χ x = 0
  · simpa only [H,fluxH,probeH,e,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
      Finset.sum_const_zero] using hasDerivAt_const t (0:ℝ)
  have v := h.eq (test m x) (test_diff m x) (test_compact m x) t ht
  have d : HasDerivAt (fun s => mollify m (u s) x) (∑ l, heat l m (W l) (u t) x) t := by
    refine v.congr_deriv ?_
    simp only [g x e,Finset.mul_sum,heat]
    have r (j : Label n) := trans_int j m
      (moll_mul_int (h.int t) (a j).diff.continuous (a j).compact) x
    simp_rw [show ∀ j : Label n, curvature j (mollify m (fun y => W j y * u t y)) x =
      ∫ y, W j y * u t y * curvature j (trans m y) x from
      fun j => curvature_repr j m (moll_mul_int (h.int t) (a j).diff.continuous (a j).compact) x]
    rw [← integral_finsetSum _ (fun j _ => r j)]
    exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun j _ => by ring)

  refine ((entropy_deriv (d.add_const δ) (reg_pos m h p t x)).const_mul (χ x ^ 2)).congr_deriv ?_
  simp only [fluxH,probeH,D,reg,← Finset.mul_sum,mul_assoc]

theorem H_deriv (h : Positive γ M T u) (v : Constants M δ a C K) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, H χ (reg m δ (u s)) x)
      (∑ l, ∫ x, fluxH l m δ χ (W l) (u t) x) t := by
  choose B i b using fun l => fluxH_dom l m h v (a l) c.continuous k
  have j (l : Label n) := fluxH_int l m h v.d (a l) c k t
  rw [← integral_finsetSum _ (fun l _ => j l)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => H χ (reg m δ (u s)))
    (F' := fun s x => ∑ l, fluxH l m δ χ (W l) (u s) x)
    (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => (H_int c.continuous k (reg_diff m δ (h.int s)).continuous).1)
    (H_int c.continuous k (reg_diff m δ (h.int t)).continuous) (integrable_finsetSum _ (fun l _ => j l)).1
    (ae_of_all _ fun x s hs => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => b l s (Ioo_subset_Icc_self hs) x))
    (integrable_finsetSum _ (fun l _ => i l)) (ae_of_all _ fun x s hs =>
      dynH m h v.d a g hs x)).2

theorem balanceH (h : Positive γ M T u) (v : Constants M δ a C K) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, H χ (reg m δ (u t)) x) - (∫ x, H χ (reg m δ (u 0)) x) = ∑ l, ∫ s in Ioc 0 t, ∫ x, fluxH l m δ χ (W l) (u s) x := by
  have d (l : Label n) :=
    (fluxH_time l m h v (a l) c k).mono (Icc_subset_Icc_right ht.2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((H_time m h v c.continuous k).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => H_deriv m h v a g c k (t := s) ⟨hs.1,hs.2.trans_le ht.2⟩)
    ((continuousOn_finsetSum _ (fun l _ => d l)).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1,
    integral_finsetSum _ (fun l _ => (d l).integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at e
  exact e.symm

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
