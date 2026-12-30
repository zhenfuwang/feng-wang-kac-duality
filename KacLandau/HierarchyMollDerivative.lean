import KacLandau.HierarchyMollSpaceTime

/-! # Strong convergence of weak spatial gradients

Time indicators recover the spatial weak derivative identity for each
fixed test. Its exceptional set can depend on the center of the
mollifier. Fubini suffices to identify the derivatives on space-time.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Convolution NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {D : ℝ × Config n → ℝ} {v : Config n}

theorem WeakDerivative.slice (w : WeakDerivative v T u D) (p : Field T u)
    (l : MemLp D 2 (space n T)) {ψ : Config n → ℝ}
    (d : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    ∀ᵐ t ∂times T, (∫ x, D (t,x) * ψ x) = -(∫ x, u t x * dir v ψ x) := by
  classical
  have j : MemLp ψ 2 volume := d.continuous.memLp_of_hasCompactSupport k
  have r : MemLp (dir v ψ) 2 volume :=
    (dir_cont v d).memLp_of_hasCompactSupport (dir_compact _ k)
  have z : Integrable (fun t => ∫ x, D (t,x) * ψ x) (times T) :=
    (l.integrable_mul (j.comp_snd (times T))).integral_prod_left
  have b : Integrable (fun t => ∫ x, u t x * dir v ψ x) (times T) :=
    (p.lp.integrable_mul (r.comp_snd (times T))).integral_prod_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun t => -(∫ x, u t x * dir v ψ x))
    z b.neg (fun s hs _ => ?_)
  let φ (t : ℝ) := if t ∈ s then ψ else 0
  have c (t) : ContDiff ℝ 1 (φ t) := by
    by_cases ht : t ∈ s
    · simpa [φ,ht] using d
    simp only [φ,ht,↓reduceIte]
    exact contDiff_const
  have a (t) : HasCompactSupport (φ t) := by
    by_cases ht : t ∈ s
    · simpa [φ,ht] using k
    simp only [φ,ht,↓reduceIte]
    exact HasCompactSupport.zero
  have y : MemLp (Function.uncurry φ) 2 (space n T) := by
    refine ((j.comp_snd (times T)).indicator (hs.preimage measurable_fst)).ae_eq ?_
    refine ae_of_all _ fun x => ?_
    by_cases h : x.1 ∈ s <;> simp [φ,h,Function.uncurry,Set.indicator]
  have x : MemLp (fun z : ℝ × Config n => dir v (φ z.1) z.2) 2 (space n T) := by
    refine ((r.comp_snd (times T)).indicator (hs.preimage measurable_fst)).ae_eq ?_
    refine ae_of_all _ fun x => ?_
    by_cases h : x.1 ∈ s <;> simp [φ,h,Set.indicator,dir]
  have m := w φ c a y x
  rw [integral_neg,← integral_indicator hs,← integral_indicator hs]
  refine Eq.trans (b := ∫ t, ∫ x, D (t,x) * φ t x ∂volume ∂times T)
    (integral_congr_ae (ae_of_all _ fun t => ?_)) ?_
  · by_cases h : t ∈ s <;> simp [Set.indicator,φ,h]
  rw [m]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun t => ?_))
  by_cases h : t ∈ s <;> simp [Set.indicator,φ,h,dir]

theorem WeakDerivative.commute (w : WeakDerivative v T u D) (p : Field T u)
    (l : MemLp D 2 (space n T)) (d : Measurable D) (m : ℕ) :
    regularize D m =ᵐ[space n T] gradient v m u := by
  have r : Measurable (gradient v m u) := by
    unfold gradient
    simp only [mollify,conv_deriv v (p.int _) (kernel_smooth m) (kernel_compact m)]
    exact p.meas_conv (dir_d v (kernel_two m)).continuous
  refine swap_ae (measurableSet_eq_fun (regularize_meas d m) r) (ae_of_all _ fun x => ?_)
  filter_upwards [w.slice p l ((translate_two m x).of_le (by decide))
    (translate_compact m x)] with t ht
  simp only [regularize,gradient,mollify,conv_deriv v (p.int _) (kernel_smooth m)
    (kernel_compact m),convolution_mul]
  simp only [translate_dir,mul_neg,integral_neg,neg_neg] at ht
  exact ht

theorem WeakDerivative.strong (w : WeakDerivative v T u D) (p : Field T u)
    (l : MemLp D 2 (space n T)) (d : Measurable D) :
    Strong (space n T) (fun m => gradient v m u) D := by
  refine ⟨fun m => p.grad_lp m v,l,(regularize_strong d l).tendsto.congr fun m => ?_⟩
  exact integral_congr_ae ((w.commute p l d m).mono fun _ hz => by simp only [hz])

theorem Local.strong_gradient (h : Local e T κ C A F G u) (i : ι) :
    ∃ D : ℝ × Config n → ℝ, Measurable D ∧ WeakDerivative (e i) T u D ∧
      Strong (space n T) (fun m => gradient (e i) m u) D := by
  obtain ⟨D,_,w⟩ := h.weak_derivative i
  have d := (Lp.stronglyMeasurable D).measurable
  exact ⟨D,d,w,w.strong h.field (Lp.memLp D) d⟩

end KacLandau.Hierarchy.Bridge.Moll
end
