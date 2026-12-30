import KacLandau.HierarchyMollChain

/-! # The local renormalized equation in divergence form

Bounded first and second derivatives suffice. In the term quadratic
in the gradients one uses their strong convergence and almost-everywhere
convergence of the bounded nonlinear coefficient along a subsequence.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {W Q : ℝ × Config n → ℝ} {D : ι → ℝ × Config n → ℝ}

section Factors
variable {U V : ℕ → ℝ × Config n → ℝ} {X Y : ℝ × Config n → ℝ}

omit [Fintype ι] in
theorem Probe.factor_strong (w : Probe e T W Q) (β : Truncation)
    (h : Strong (space n T) U X) (a : ∀ᵐ z ∂space n T, Tendsto (fun m => U m z) atTop (𝓝 (X z))) :
    Strong (space n T) (fun m => factor β W (U m)) (factor β W X) :=
  (Strong.const w.space_lp).multiplier (v := fun m z => β.first (U m z)) (g := fun z => β.first (X z))
    (fun m => β.first_cont.comp_aestronglyMeasurable (h.lp m).aestronglyMeasurable)
    (β.first_cont.comp_aestronglyMeasurable h.limit.aestronglyMeasurable)
    (a.mono fun _ hz => (β.first_cont.tendsto _).comp hz) (fun _ _ => β.bound.choose_spec _)
    (fun _ => β.bound.choose_spec _)

omit [Fintype ι] in
theorem Probe.factorDir_strong (w : Probe e T W Q) (β : Truncation)
    (h : Strong (space n T) U X) (a : ∀ᵐ z ∂space n T, Tendsto (fun m => U m z) atTop (𝓝 (X z)))
    (k : Strong (space n T) V Y) (i : ι) :
    Strong (space n T) (fun m => factorDir (e i) β W (U m) (V m)) (factorDir (e i) β W X Y) := by
  have r := (Strong.const (w.first i)).multiplier
    (v := fun m z => β.first (U m z)) (g := fun z => β.first (X z))
    (fun m => β.first_cont.comp_aestronglyMeasurable (h.lp m).aestronglyMeasurable)
    (β.first_cont.comp_aestronglyMeasurable h.limit.aestronglyMeasurable)
    (a.mono fun _ hz => (β.first_cont.tendsto _).comp hz) (fun _ _ => β.bound.choose_spec _)
    (fun _ => β.bound.choose_spec _)
  have t := k.multiplier (v := fun m z => β.second (U m z)) (g := fun z => β.second (X z))
    (fun m => β.cont.comp_aestronglyMeasurable (h.lp m).aestronglyMeasurable)
    (β.cont.comp_aestronglyMeasurable h.limit.aestronglyMeasurable)
    (a.mono fun _ hz => (β.cont.tendsto _).comp hz) (fun _ _ => β.bound₂.choose_spec _)
    (fun _ => β.bound₂.choose_spec _)
  exact r.add (t.multiplier (v := fun _ => W) (g := W)
    (fun _ => w.space_lp.aestronglyMeasurable) w.space_lp.aestronglyMeasurable
    (ae_of_all _ fun _ => tendsto_const_nhds) (fun _ => w.bound.choose_spec) w.bound.choose_spec)

end Factors

structure Derivatives (e : ι → Config n) (T : ℝ) (u : ℝ → Config n → ℝ)
    (D : ι → ℝ × Config n → ℝ) : Prop where
  measurable : ∀ i, Measurable (D i)
  lp : ∀ i, MemLp (D i) 2 (space n T)
  weak : ∀ i, WeakDerivative (e i) T u (D i)

theorem Local.derivatives (h : Local e T κ C A F G u) :
    ∃ D, Derivatives e T u D := by
  choose D d w s using h.strong_gradient
  exact ⟨D,d,fun i => (s i).limit,w⟩

theorem Local.renormalized (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j)) (d : Derivatives e T u D)
    (w : Probe e T W Q) (β : Truncation) :
    -(∫ z, Q z * β.val (Function.uncurry u z) ∂space n T) =
      (∫ z, factor β W (Function.uncurry u) z * Function.uncurry G z ∂space n T) +
      ∑ i, ∫ z, factorDir (e i) β W (Function.uncurry u) (D i) z *
        limitingFlux e A F u D i z ∂space n T := by
  have p : Strong (space n T) (fun m => smoothed m u) (Function.uncurry u) :=
    regularize_strong h.field.joint h.field.lp
  have g : Strong (space n T) (fun m => smoothed m G) (Function.uncurry G) :=
    regularize_strong h.scalar.joint h.scalar.lp
  obtain ⟨σ,s,a⟩ := p.subsequence
  have b := p.along s
  have f := h.flux_strong c d.lp d.measurable d.weak
  have r (i) := ((d.weak i).strong h.field (d.lp i) (d.measurable i)).along s
  have t := ((Strong.const w.time_lp).pair (β.strong b)).neg
  have y := ((w.factor_strong β b a).pair (g.along s)).add
    (tendsto_finsetSum Finset.univ fun i _ =>
      (w.factorDir_strong β b a (r i) i).pair ((f i).along s))
  exact tendsto_nhds_unique (t.congr fun m => h.chain (σ m) (fun i => (f i).lp _) w β) y

end KacLandau.Hierarchy.Bridge.Moll
end
