import KacLandau.DualIdentity
import KacLandau.BackwardEquation
import KacLandau.VolumeLimit

/-!
# Propagation of terminal concentration

Freeze the scalar pairing before an arbitrary starting time τ_N. This gives a
uniform estimate on the entire interval from the same backward inequality.
Jensen's inequality for the collision walk transfers it to the dual observable.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Duality

variable {X : Type*} [MeasurableSpace X]

theorem along_start {T : ℝ} {τ : ℕ → ℝ} (uτ : ∀ n, τ n ∈ Icc 0 T)
    {μ : ℝ → Measure X} [∀ t, IsProbabilityMeasure (μ t)]
    {V : ℝ → X × X → ℝ} {u : ℝ → X → ℝ}
    {P : ∀ n : ℕ, Measure (Fin n → X)} {B : ℝ → ℝ}
    (hb : IntegrableOn B (Ioo 0 T))
    (hc : ∀ᵐ t, t ∈ Ioo 0 T → Control (μ t) (V t) (u t) (B t))
    {w : ∀ n, Test (Fin n → X)} {E : ℕ → ℝ → ℝ}
    (h : ∀ n, DualTrace T μ V u (P n) (w n) (E n))
    (hw : Tendsto (fun n => ∫ x, w n x ∂law n (μ T)) atTop (𝓝 0)) :
    Tendsto (fun n => E n (τ n)) atTop (𝓝 0) := by
  let H := fun n t => E n (max t (τ n))
  have l (n : ℕ) {t : ℝ} (ht : τ n < t) : H n =ᶠ[𝓝 t] E n := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact congrArg (E n) (max_eq_left (le_of_lt hs))
  have r (n : ℕ) {t : ℝ} (ht : t < τ n) : H n =ᶠ[𝓝 t] fun _ => E n (τ n) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact congrArg (E n) (max_eq_right (le_of_lt hs))
  have pos (n t) (ht : t ∈ Icc 0 T) : 0 ≤ H n t :=
    (h n).pos _ ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (uτ n).2⟩
  have q : Backward 0 T B H := by
    refine ⟨(uτ 0).1.trans (uτ 0).2,hb,?_,pos,?_,?_,?_⟩
    · exact fun n => (h n).cont.comp (f := fun t => max t (τ n))
        (continuous_id.max continuous_const).continuousOn
        (fun _ ht => ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (uτ n).2⟩)
    · refine fun n => ⟨τ n,fun t ht e => ?_⟩
      rcases e.symm.lt_or_gt with p|p
      · exact (l n p).differentiableAt_iff.mpr ((h n).diff _ ht)
      exact (r n p).differentiableAt_iff.mpr (differentiableAt_const _)
    · intro n
      filter_upwards [hc,(h n).dual,Backward.ae_ne (τ n)] with t ht hy ne ti
      rcases ne.symm.lt_or_gt with p|p
      · rw [(l n p).deriv_eq]
        exact hy ti (fun _ => 64 * B t) continuous_const (ht ti).crude
      rw [(r n p).deriv_eq,deriv_const,abs_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans (ht ti).one_le)
    filter_upwards [hc,ae_all_iff.mpr (fun n => (h n).dual),
      ae_all_iff.mpr (fun n => Backward.ae_ne (τ n))] with t ht hy ne ti
    let R := Control.remainder (μ t) (V t) (u t)
    refine ⟨R,(ht ti).remainder_lim,?_⟩
    intro n p hp
    rcases (ne n).symm.lt_or_gt with z|z
    · rw [(l n z).deriv_eq,(l n z).eq_of_nhds]
      exact hy n ti
        (fun e => 16 * p * (B t * (e + (1/4:ℝ)^p) + R n))
        (by fun_prop) (fun y => (ht ti).test_le y hp)
    rw [(r n z).deriv_eq,deriv_const,abs_zero]
    have a := pos n _ (Ioo_subset_Icc_self ti)
    have b := zero_le_one.trans (ht ti).one_le
    have g : 0 ≤ R n := add_nonneg (mul_nonneg (by norm_num) (Centered.ghostError_nonneg _ _ _))
      (integral_nonneg fun _ => abs_nonneg _)
    positivity
  have v := q.propagate (hw.congr (fun n => by
    unfold H; rw [max_eq_left (uτ n).2,(h n).terminal]))
  exact v.congr fun n => by unfold H; rw [max_eq_right (uτ n).1]

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

/-- A symmetric representative of the same backward walk for all spatial
tests in L¹ of Lebesgue measure. Its weak equation follows from
Represents.weak, including for data that vanish on sets of positive measure. -/
def IsDual (γ T : ℝ) (w : ∀ n, Test (Config n))
    (Φ : ∀ n, ℝ → Test (Config n)) : Prop :=
  ∀ n, (∀ t (σ : Perm n) x, Φ n t (x ∘ σ) = Φ n t x) ∧ Represents γ T (w n) (Φ n)

/-- Transfer the Lebesgue pairing to an arbitrary product probability law.
No lower bound on the density is needed. -/
theorem product_limit {n : ℕ} {w : Test (Config n)} {Φ : ℝ → Test (Config n)}
    (h : Represents γ T w Φ) (t : ℝ) (P : PDF Velocity)
    (g : Config n → ℝ) (i : Integrable g (law n P.prob)) :
    Tendsto (fun m => ∫ x, (collisions γ n).atTime m (T-t) w x * g x ∂law n P.prob)
      subnet (𝓝 (∫ x, Φ t x * g x ∂law n P.prob)) := by
  have q := P.tensor_int.mp i
  have l := (collisions γ n).limit q w (T-t)
  have e (z : Test (Config n)) : pair (fun x => (∏ i, P (x i)) * g x) z =
      ∫ x, z x * g x ∂law n P.prob := by
    rw [P.tensor_expect]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [mul_assoc, mul_comm (g x)]
  rw [h t _ q, e] at l
  exact l.congr fun _ => e _

theorem concentration (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (w : ∀ n, Test (Config n)) (sym : ∀ n (σ : Perm n) x, w n (x ∘ σ) = w n x)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hw : Tendsto (fun n => ∫ x, (w n x - c)^2 ∂law n (f T).prob) atTop (𝓝 0)) :
    ∃ Φ : ∀ n, ℝ → Test (Config n), IsDual γ T w Φ ∧
      TendstoUniformlyOn (fun n t => ∫ x, (Φ n t x - c)^2 ∂law n (f t).prob)
        (fun _ => 0) atTop (Icc 0 T) := by
  choose Φ hs hr using fun n t => volume_backward_limit γ (T-t) (w n) (sym n)
  have r (n) : Represents γ T (w n) (Φ n) := hr n
  refine ⟨Φ,fun n => ⟨hs n,r n⟩,uniform_zero_of_along (nonempty_Icc.mpr p.le) ?_⟩
  intro τ hτ
  let z (n : ℕ) := sqTest (w n) c hc
  obtain ⟨i,q⟩ := control h info moment p
  have u := along_start hτ i q (fun n => trace h sys info moment p (z n)) hw
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) u
  refine BackwardLimit.square_limit (law n (f (τ n)).prob)
    (w := fun m => (collisions γ n).atTime m (T-τ n) (w n))
    (v := fun m => (collisions γ n).atTime m (T-τ n) (z n))
    hc (collision_square γ (T-τ n) (w n) c hc)
    (fun g hg => product_limit (r n) (τ n) (f (τ n)) g (hg.integrable (by norm_num))) ?_
  exact ((collisions γ n).limit ((f (τ n)).tensor n).int (z n) (T-τ n)).congr
    (fun _ => prod_eq _ _)

end KacLandau.Duality
end
