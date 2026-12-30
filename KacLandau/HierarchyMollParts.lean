import KacLandau.HierarchyMollRenormalize

/-! # Two weak integration by parts identities for the chain rule

The lower order flux is integrated against the nonlinear test. In the
diffusion term one moves a derivative of the truncation back onto a
smooth spatial test. Both steps follow by strong approximation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root

variable {n : ℕ} {ι : Type} {T : ℝ}
    {u : ℝ → Config n → ℝ} {e : ι → Config n} {v : Config n}
    {X D W Q : ℝ × Config n → ℝ}

structure SpatialProbe (v : Config n) (T : ℝ) (X : ℝ × Config n → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ 1 (fun x => X (t,x))
  compact : ∀ t, HasCompactSupport (fun x => X (t,x))
  lp : MemLp X 2 (space n T)
  first : MemLp (probeDir v X) 2 (space n T)

theorem WeakDerivative.against (d : WeakDerivative v T u D)
    (a : MemLp (Function.uncurry u) 2 (space n T)) (b : MemLp D 2 (space n T))
    (q : SpatialProbe v T X) :
    (∫ z, D z * X z ∂space n T) =
      -(∫ z, Function.uncurry u z * probeDir v X z ∂space n T) := by
  rw [integral_prod (fun z => D z * X z) (b.integrable_mul q.lp),
    integral_prod (fun z => Function.uncurry u z * probeDir v X z) (a.integrable_mul q.first)]
  exact d (fun t x => X (t,x)) q.smooth q.compact q.lp q.first

theorem Probe.factor_probe (w : Probe e T W Q) (p : Field T u)
    (β : Truncation) (i : ι) (m : ℕ) :
    SpatialProbe (e i) T (factor β W (smoothed m u)) := by
  refine ⟨fun t => (β.first_smooth.comp (Barrier.Entropy.Root.smooth m (p.int t))).mul (w.smooth t),
    fun t => (w.compact t).mul_left,w.factor_lp β (p.smooth_lp m),?_⟩
  refine (w.factorDir_lp β (p.smooth_lp m) (p.grad_lp m (e i)) i).ae_eq ?_
  exact ae_of_all _ fun z => (factor_grad β W (U := smoothed m u)
    (e i) z.1 (Barrier.Entropy.Root.smooth m (p.int z.1)) (w.smooth z.1) z.2).symm

theorem Derivatives.factor_parts {Y : ι → ℝ × Config n → ℝ}
    (d : Derivatives e T u Y) (p : Field T u) (w : Probe e T W Q)
    (β : Truncation) (i : ι) {L : ℝ → Config n → ℝ} (r : WeakDerivative (e i) T L D)
    (a : MemLp (Function.uncurry L) 2 (space n T)) (b : MemLp D 2 (space n T)) :
    (∫ z, factorDir (e i) β W (Function.uncurry u) (Y i) z * Function.uncurry L z ∂space n T) =
      -(∫ z, factor β W (Function.uncurry u) z * D z ∂space n T) := by
  have h : Strong (space n T) (fun m => smoothed m u) (Function.uncurry u) :=
    regularize_strong p.joint p.lp
  obtain ⟨σ,s,t⟩ := h.subsequence
  have g := ((d.weak i).strong p (d.lp i) (d.measurable i)).along s
  have y := ((Strong.const b).pair (w.factor_strong β (h.along s) t)).neg
  have j := (Strong.const a).pair (w.factorDir_strong β (h.along s) t g i)
  simp only [mul_comm _ (Function.uncurry L _),mul_comm _ (D _)]
  refine tendsto_nhds_unique j (y.congr fun m => ?_)
  have l := r.against a b (w.factor_probe p β i (σ m))
  rw [l,neg_neg]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg (Function.uncurry L z * ·) ?_)
  exact factor_grad β W (U := smoothed (σ m) u) (e i) z.1
    (smooth (σ m) (p.int z.1)) (w.smooth z.1) z.2

theorem Truncation.smooth (β : Truncation) : ContDiff ℝ 1 β.val :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (β.d x).differentiableAt,by
    rw [show deriv β.val = β.first from funext fun x => (β.d x).deriv]
    exact β.first_cont⟩

theorem Truncation.partial (β : Truncation) (v : Config n)
    {f : Config n → ℝ} (p : ContDiff ℝ 1 f) (x : Config n) :
    dir v (fun y => β.val (f y)) x = β.first (f x) * dir v f x := by
  have k := (β.d _).comp_hasFDerivAt x (p.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (β.val ∘ f) x v = _
  rw [k.fderiv]
  rfl

theorem WeakDerivative.chain_parts (d : WeakDerivative v T u D) (p : Field T u)
    (a : MemLp D 2 (space n T)) (b : Measurable D)
    (q : SpatialProbe v T X) (β : Truncation) :
    (∫ z, X z * (β.first (Function.uncurry u z) * D z) ∂space n T) =
      -(∫ z, probeDir v X z * β.val (Function.uncurry u z) ∂space n T) := by
  have h : Strong (space n T) (fun m => smoothed m u) (Function.uncurry u) :=
    regularize_strong p.joint p.lp
  obtain ⟨σ,s,t⟩ := h.subsequence
  have g := (d.strong p a b).along s
  have k := g.multiplier (v := fun m z => β.first (smoothed (σ m) u z))
    (g := fun z => β.first (Function.uncurry u z))
    (fun m => β.first_cont.comp_aestronglyMeasurable (p.smooth_lp (σ m)).aestronglyMeasurable)
    (β.first_cont.comp_aestronglyMeasurable p.lp.aestronglyMeasurable)
    (t.mono fun _ hz => (β.first_cont.tendsto _).comp hz) (fun _ _ => β.bound.choose_spec _)
    (fun _ => β.bound.choose_spec _)
  have l := β.strong (h.along s)
  refine tendsto_nhds_unique ((Strong.const q.lp).pair k)
    (((Strong.const q.first).pair l).neg.congr fun m => ?_)
  let V (z : ℝ × Config n) := β.val (smoothed (σ m) u z)
  let R (z : ℝ × Config n) := β.first (smoothed (σ m) u z) * gradient v (σ m) u z
  change -(∫ z, probeDir v X z * V z ∂space n T) = ∫ z, X z * R z ∂space n T
  rw [integral_prod (fun z => probeDir v X z * V z) (q.first.integrable_mul (l.lp m)),
    integral_prod (fun z => X z * R z) (q.lp.integrable_mul (k.lp m)),← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have j := parts v (q.smooth t) (q.compact t) (β.smooth.comp (smooth (σ m) (p.int t)))
  simp only [Function.comp_def,β.partial _ (smooth (σ m) (p.int t))] at j
  exact j.symm

end KacLandau.Hierarchy.Bridge.Moll
end
