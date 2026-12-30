import KacLandau.AppendixNextEnergy
import KacLandau.IntegratedSystem

/-! # Localization of the integrated master equation for a signed difference -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

variable {M γ T : ℝ} {u : ℝ → Config n → ℝ}
  {W : Label n → Config n → ℝ}

structure Dynamics (γ M T : ℝ) (u : ℝ → Config n → ℝ) : Prop where
  pos : 0 < M
  int : ∀ t, Integrable (u t)
  cap : ∀ t ∈ Icc 0 T, ∀ᵐ x, |u t x| ≤ M
  mass : ∀ t, lOne (u t) ≤ 2
  cont : ∀ φ, Integrable φ → ContinuousOn (fun t => ∫ x, u t x * φ x) (Icc 0 T)
  eq : ∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s => ∫ x, u s x * φ x) (∫ x, u t x * landauMaster γ n φ x) t

structure Flow (γ M T : ℝ) (u : ℝ → Config n → ℝ) : Prop extends Dynamics γ M T u where
  init : ∀ φ, Integrable φ → (∫ x, u 0 x * φ x) = 0

theorem flow {P : PDF (Config n)} {F G : ℝ → PDF (Config n)}
    (a : IntegratedWeak (landauMaster γ n) T P F)
    (b : IntegratedWeak (landauMaster γ n) T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T) :
    ∃ M, Flow γ M T (fun t => (F t).val - (G t).val) := by
  obtain ⟨A,hA,c⟩ := a.cap p
  obtain ⟨B,hB,d⟩ := b.cap p
  let u (t) := (F t).val - (G t).val
  have e {φ : Config n → ℝ} (i : Integrable φ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x, u t x * φ x) = (∫ x, φ x ∂(F t).prob) - ∫ x, φ x ∂(G t).prob := by
    obtain ⟨v⟩ := Scheme.Start.exists_of_cap (P := F t) hA (c t ht)
    obtain ⟨w⟩ := Scheme.Start.exists_of_cap (P := G t) hB (d t ht)
    rw [PDF.expect,PDF.expect,← integral_sub ((F t).expect_int.mp (v.expect_int i))
      ((G t).expect_int.mp (w.expect_int i))]
    simp only [u,Pi.sub_apply,sub_mul]
  refine ⟨A+B,⟨add_pos hA hB,fun t => (F t).int.sub (G t).int,?_,?_,?_,?_⟩,?_⟩
  · intro t ht
    filter_upwards [c t ht,d t ht] with x hx hy
    simpa only [Pi.sub_apply,abs_of_nonneg ((F t).nonneg x),abs_of_nonneg ((G t).nonneg x)]
      using (abs_sub (F t x) (G t x)).trans (add_le_add
        (show |F t x| ≤ A by rwa [abs_of_nonneg ((F t).nonneg x)])
        (show |G t x| ≤ B by rwa [abs_of_nonneg ((G t).nonneg x)]))
  · intro t
    refine (integral_mono ((F t).int.sub (G t).int).abs
      ((F t).int.add (G t).int) (fun x => ?_)).trans ?_
    · simpa only [Pi.sub_apply,Pi.add_apply,abs_of_nonneg ((F t).nonneg x),
        abs_of_nonneg ((G t).nonneg x)] using abs_sub (F t x) (G t x)
    rw [integral_add' (F t).int (G t).int,(F t).mass,(G t).mass]
    norm_num
  · intro φ i
    exact ((weak_pairing (fun _ v k => a.cont v k) hA c i).sub
      (weak_pairing (fun _ v k => b.cont v k) hB d i)).congr (e i)
  · intro φ v k t ht
    have q (H : ℝ → PDF (Config n)) := integrated_iff (P := P) (F := H) p (fun φ v k => (master_consistent lo hi n φ v k).int')
    have h := ((((q F).mp a).equation φ v k).2 t ht).2.sub ((((q G).mp b).equation φ v k).2 t ht).2
    rw [e (master_consistent lo hi n φ v k).int' t (Ioo_subset_Icc_self ht)]
    exact h.congr_of_eventuallyEq (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs =>
      e (v.continuous.integrable_of_hasCompactSupport k) s hs)
  · intro φ i
    exact (e i 0 ⟨le_rfl,p.le⟩).trans (by rw [a.initial,b.initial,sub_self])

def Squared (m : ℕ) (χ f : Config n → ℝ) (x : Config n) :=
  χ x ^ 2 * mollify m f x ^ 2

def Good (γ : ℝ) (χ : Config n → ℝ) (W : Label n → Config n → ℝ) (m : ℕ) :=
  ∀ x, χ x ≠ 0 → ∀ y, landauMaster γ n (test m x) y =
    ∑ l, W l y * curvature l (trans m y) x

theorem dyn (h : Dynamics γ M T u) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Config n) :
    HasDerivAt (fun s => Squared m χ (u s) x) (∑ l, flux l m χ (W l) (u t) x) t := by
  by_cases e : χ x = 0
  · simpa only [Squared,flux,e,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,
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
  refine ((d.pow 2).const_mul (χ x ^ 2)).congr_deriv ?_
  simp only [flux,← Finset.mul_sum]
  norm_num
  ring


theorem moll_time (h : Dynamics γ M T u) (x : Config n) :
    ContinuousOn (fun t => mollify m (u t) x) (Icc 0 T) :=
  h.cont _ ((test_diff m x).continuous.integrable_of_hasCompactSupport (test_compact m x))

theorem heat_time (h : Dynamics γ M T u) (a : Patch l χ w) (x : Config n) :
    ContinuousOn (fun t => heat l m w (u t) x) (Icc 0 T) := by
  refine (h.cont (fun y => w y * curvature l (trans m y) x)
    ((a.diff.continuous.mul (trans_cont l m x)).integrable_of_hasCompactSupport
      a.compact.mul_right)).congr (fun t _ => ?_)
  rw [heat,curvature_repr l m (moll_mul_int (h.int t) a.diff.continuous a.compact)]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

theorem flux_dom (h : Dynamics γ M T u) (a : Patch l χ w) (c : Continuous χ)
    (k : HasCompactSupport χ) :
    ∃ B : Config n → ℝ, Integrable B ∧
      ∀ t ∈ Icc 0 T, ∀ x, ‖flux l m χ w (u t) x‖ ≤ B x := by
  obtain ⟨C,p,b⟩ := trans_bound m n
  obtain ⟨D,d⟩ := a.compact.exists_bound_of_continuous a.diff.continuous
  have q := (norm_nonneg _).trans (d 0)
  let R (x) := C * (‖rel l x‖ + ‖rel l x‖ ^ 2)
  have r : Continuous R := by unfold R; fun_prop
  refine ⟨fun x => (2*χ x ^ 2*M)*(2*(D*R x)),
    (((continuous_const.mul (c.pow 2)).mul continuous_const).mul
      (continuous_const.mul (continuous_const.mul r))).integrable_of_hasCompactSupport
        (sq_compact k).mul_left.mul_right.mul_right,fun t ht x => ?_⟩
  have e : ‖heat l m w (u t) x‖ ≤ 2*(D*R x) := by
    have i := moll_mul_int (h.int t) a.diff.continuous a.compact
    have y : 0 ≤ R x := by unfold R; positivity
    rw [heat,curvature_repr l m i,norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ((integral_mono (trans_int l m i x).abs
        ((h.int t).abs.mul_const (D*R x)) (fun z => ?_)).trans ?_)
    · dsimp only
      rw [abs_mul,abs_mul,mul_comm |w z|,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by simpa using d z)
        (b l x z) (abs_nonneg _) q) (abs_nonneg _)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.mass t) (by positivity)
  rw [flux,norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ 2*χ x^2 by positivity),
    norm_eq_abs (mollify _ _ _)]
  have := h.pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left (moll_bound m (h.int t) (h.cap t ht) x)
    (by positivity)) e (norm_nonneg _) (by positivity)

theorem flux_time (h : Flow γ M T u) (a : Patch l χ w) (c : Continuous χ)
    (k : HasCompactSupport χ) :
    ContinuousOn (fun t => ∫ x, flux l m χ w (u t) x) (Icc 0 T) := by
  obtain ⟨B,i,r⟩ := flux_dom l m h.toDynamics a c k
  exact continuousOn_of_dominated
    (fun t _ => (flux_int l m c k a.diff.continuous a.compact (h.int t)).1)
    (fun t ht => ae_of_all _ (r t ht)) i (ae_of_all _ fun x =>
      (continuousOn_const.mul (moll_time m h.toDynamics x)).mul (heat_time l m h.toDynamics a x))


theorem squared_int (c : Continuous χ) (k : HasCompactSupport χ) (i : Integrable f) :
    Integrable (Squared m χ f) :=
  ((c.pow 2).mul ((smooth m i).continuous.pow 2)).integrable_of_hasCompactSupport
    (sq_compact k).mul_right

theorem squared_time (h : Flow γ M T u) (c : Continuous χ) (k : HasCompactSupport χ) :
    ContinuousOn (fun t => ∫ x, Squared m χ (u t) x) (Icc 0 T) := by
  refine continuousOn_of_dominated (fun t _ => (squared_int m c k (h.int t)).1)
    (fun t ht => ae_of_all _ fun x => ?_)
    (((c.pow 2).integrable_of_hasCompactSupport (sq_compact k)).mul_const (M^2))
    (ae_of_all _ fun x => continuousOn_const.mul ((moll_time m h.toDynamics x).pow 2))
  rw [Squared,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (moll_bound m (h.int t) (h.cap t ht) x) 2

theorem squared_deriv (h : Flow γ M T u) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    (c : Continuous χ) (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, Squared m χ (u s) x)
      (∑ l, ∫ x, flux l m χ (W l) (u t) x) t := by
  choose B i b using fun l => flux_dom l m h.toDynamics (a l) c k
  have j (l : Label n) := flux_int l m c k (a l).diff.continuous (a l).compact (h.int t)
  rw [← integral_finsetSum _ (fun l _ => j l)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => Squared m χ (u s))
    (F' := fun s x => ∑ l, flux l m χ (W l) (u s) x)
    (Ioo_mem_nhds ht.1 ht.2)
    (Eventually.of_forall fun s => (squared_int m c k (h.int s)).1)
    (squared_int m c k (h.int t)) (integrable_finsetSum _ (fun l _ => j l)).1
    (ae_of_all _ fun x s hs => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => b l s (Ioo_subset_Icc_self hs) x))
    (integrable_finsetSum _ (fun l _ => i l)) (ae_of_all _ fun x s hs =>
      dyn m h.toDynamics a g hs x)).2

theorem balance (h : Flow γ M T u) (a : ∀ l, Patch l χ (W l)) (g : Good γ χ W m)
    (c : Continuous χ) (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, Squared m χ (u t) x) = ∑ l, ∫ s in Ioc 0 t, ∫ x, flux l m χ (W l) (u s) x := by
  have d (l : Label n) :=
    (flux_time l m h (a l) c k).mono (Icc_subset_Icc_right ht.2)
  have z : (∫ x, Squared m χ (u 0) x) = 0 := by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun x => by
      have r : mollify m (u 0) x = 0 :=
        h.init _ ((test_diff m x).continuous.integrable_of_hasCompactSupport (test_compact m x))
      simp [Squared,r]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((squared_time m h c k).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => squared_deriv m h a g c k (t := s) ⟨hs.1,hs.2.trans_le ht.2⟩)
    ((continuousOn_finsetSum _ (fun l _ => d l)).intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_of_le ht.1,z,sub_zero,
    integral_finsetSum _ (fun l _ => (d l).integrableOn_Icc.mono_set Ioc_subset_Icc_self)] at e
  exact e.symm

theorem error_time (h : Flow γ M T u) (a : Patch l χ w) (c : ContDiff ℝ 1 χ)
    (k : HasCompactSupport χ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun j => ∫ s in Ioc 0 t, excess l j M χ w (u s)) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := excess_bdd l c k a h.pos
  have y : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have e (j) : ContinuousOn (fun s => excess l j M χ w (u s)) (Icc 0 T) :=
    continuousOn_const.sup ((flux_time l j h a c.continuous k).sub continuousOn_const)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ => B)
    (f := (fun _ => (0:ℝ))) (F := fun j s => excess l j M χ w (u s))
    (fun j => ((e j).mono (show Ioc 0 t ⊆ Icc 0 T from
      fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)).aestronglyMeasurable measurableSet_Ioc)
    (integrable_const B) (fun j => y.mono fun s hs => b j (h.int s) (h.cap s hs) (h.mass s))
    (y.mono fun s hs => excess_lim l c k a h.pos (h.int s) (h.cap s hs))

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
