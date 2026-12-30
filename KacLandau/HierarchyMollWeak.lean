import KacLandau.HierarchyMollEnergy
import KacLandau.EntropyRootApprox

/-! # A space-time weak derivative of the original field

Duality with smooth spatial tests identifies the Hilbert space limit
of the gradients of the regularizations. No pointwise gradient of the
distributional solution is used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Compactness

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ} {e : ι → Config n}

theorem fixed_pair {f g : Config n → ℝ} (i : Integrable f)
    (a : MemLp f 2 volume) (b : MemLp g 2 volume) {B : ℝ} (d : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun m => ∫ x, mollify m f x * g x) atTop (𝓝 (∫ x, f x * g x)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun m => lOne (mollify m f - f) * B) atTop (𝓝 0) by
      simpa using (strong i).mul_const B))
  intro m
  have j := (moll_bound_sq m i a).1
  have k : Integrable (fun x => mollify m f x * g x) := j.integrable_mul b
  have l : Integrable (fun x => f x * g x) := a.integrable_mul b
  rw [Real.dist_eq,← integral_sub k l,lOne,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono (k.sub l).abs
    (((int m i).sub i).abs.mul_const _) ?_)
  intro x
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (d x)) (abs_nonneg _)

theorem Field.weak (p : Field T u) {g : ℝ × Config n → ℝ} (b : MemLp g 2 (space n T))
    (d : ∀ᵐ t ∂times T, ∃ B, ∀ x, ‖g (t,x)‖ ≤ B) :
    Tendsto (fun m => ∫ t, pairAt volume (smoothed m u) g t ∂times T) atTop
      (𝓝 (∫ t, pairAt volume (Function.uncurry u) g t ∂times T)) := by
  have c := b.integrable_sq.integral_prod_left
  refine tendsto_integral_of_dominated_convergence
    (fun t => Moll.square (u t) + Moll.square (fun x => g (t,x)))
    (fun m => ((p.smooth_lp m).integrable_mul b).integral_prod_left.aestronglyMeasurable)
    (p.square.add c) ?_ ?_
  · intro m
    filter_upwards [p.slices,slices_l2 b] with t ht it
    obtain ⟨j,r⟩ := moll_bound_sq m (p.int t) ht
    rw [Real.norm_eq_abs]
    refine (Frame.pairing_bound j it).trans ?_
    let v := fun x => g (t,x)
    change √(Moll.square (mollify m (u t))) * √(Moll.square v) ≤ Moll.square (u t) + Moll.square v
    nlinarith only [r,square_nn (u t),square_nn v,
      Real.sq_sqrt (square_nn (mollify m (u t))),Real.sq_sqrt (square_nn v),
      sq_nonneg (√(Moll.square (mollify m (u t))) - √(Moll.square v))]
  filter_upwards [p.slices,slices_l2 b,d] with t a j h
  exact fixed_pair (p.int t) a j h.choose_spec

abbrev gradient (v : Config n) (m : ℕ) (u : ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  dir v (mollify m (u z.1)) z.2

def gradientBudget (e : ι → Config n) (T κ : ℝ) (C : ℝ≥0) (F : ι → ℝ → Config n → ℝ)
    (G u : ℝ → Config n → ℝ) :=
  (∫ t, cost e C κ F G u t ∂times T) / κ^2

theorem Local.gradient_norm (h : Local e T κ C A F G u) (i : ι) (m : ℕ) :
    ‖(h.field.grad_lp m (e i)).toLp (gradient (e i) m u)‖ ≤
      √(gradientBudget e T κ C F G u) := by
  have y : MemLp (gradient (e i) m u) 2 ((times T).prod volume) := h.field.grad_lp m (e i)
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,l2_pair y y]
  have j : (∫ t, pairAt volume (gradient (e i) m u) (gradient (e i) m u) t ∂times T) ≤
      ∫ t, dissipation e (mollify m (u t)) ∂times T := by
    refine integral_mono (f := pairAt volume (gradient (e i) m u) (gradient (e i) m u))
      (y.integrable_mul y).integral_prod_left (dissipation_int e m h.field) ?_
    intro t
    simp only [pairAt,← sq,gradient]
    exact Finset.single_le_sum (f := fun j => square (dir (e j) (mollify m (u t))))
      (fun _ _ => square_nn _) (Finset.mem_univ i)
  exact j.trans ((le_div_iff₀ (sq_pos_of_pos h.kp)).mpr
    ((mul_comm _ _).le.trans (h.gradient_estimate m)))

def WeakDerivative (v : Config n) (T : ℝ) (u : ℝ → Config n → ℝ)
    (D : ℝ × Config n → ℝ) :=
  ∀ φ : ℝ → Config n → ℝ, (∀ t, ContDiff ℝ 1 (φ t)) → (∀ t, HasCompactSupport (φ t)) →
    MemLp (Function.uncurry φ) 2 (space n T) →
    MemLp (fun z : ℝ × Config n => dir v (φ z.1) z.2) 2 (space n T) →
    (∫ t, ∫ x, D (t,x) * φ t x ∂volume ∂times T) =
      -(∫ t, ∫ x, u t x * dir v (φ t) x ∂volume ∂times T)

theorem Local.weak_derivative (h : Local e T κ C A F G u) (i : ι) :
    ∃ D : Lp ℝ 2 (space n T), ‖D‖ ≤ √(gradientBudget e T κ C F G u) ∧
      WeakDerivative (e i) T u D := by
  let U (m : ℕ) := (h.field.grad_lp m (e i)).toLp (gradient (e i) m u)
  obtain ⟨D,r⟩ := hilbert_subnet (F := U) (h.gradient_norm i)
  refine ⟨D,?_,?_⟩
  · rcases eq_or_ne D 0 with z|z
    · rw [z,norm_zero]; exact Real.sqrt_nonneg _
    have j := le_of_tendsto' (r D) (fun m => (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.gradient_norm i m) (norm_nonneg D)))
    rw [real_inner_self_eq_norm_sq,sq] at j
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr z)).mp j
  intro φ d k b g
  have q := h.field.weak g (ae_of_all _ fun t =>
    (dir_compact (e i) (k t)).exists_bound_of_continuous (dir_cont (e i) (d t)))
  have l := r (b.toLp (Function.uncurry φ))
  have eq : ⟪D,b.toLp (Function.uncurry φ)⟫ =
      ∫ t, ∫ x, D (t,x) * φ t x ∂volume ∂times T := by
    rw [L2.inner_def]
    have j : Integrable (fun z => D z * φ z.1 z.2) ((times T).prod volume) :=
      (Lp.memLp _).integrable_mul b
    exact (integral_congr_ae (b.coeFn_toLp.mono fun z hz => by
      simp only [Real.inner_apply,hz,Function.uncurry])).trans (integral_prod _ j)
  rw [eq] at l
  refine tendsto_nhds_unique l ((q.neg.mono_left subnet_le).congr fun m => ?_)
  have a : MemLp (gradient (e i) m u) 2 ((times T).prod volume) := h.field.grad_lp m (e i)
  change _ = ⟪a.toLp _,b.toLp _⟫
  rw [l2_pair a b,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h.compact] with t ht
  have y : HasCompactSupport (mollify m (u t)) := ht.convolution _ (kernel_compact m)
  exact neg_eq_iff_eq_neg.mpr (parts (e i) (smooth m (h.field.int t)) y (d t))

end KacLandau.Hierarchy.Bridge.Moll
end
