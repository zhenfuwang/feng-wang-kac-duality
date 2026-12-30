import KacLandau.HierarchyMollTruncation

/-! # Testing a smoothed equation by the derivative of a truncation -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll
open Barrier.Entropy.Root Trace

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {W Q : ℝ × Config n → ℝ}

abbrev probeDir (v : Config n) (W : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  dir v (fun y => W (z.1,y)) z.2

def factor (β : Truncation) (W U : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  β.first (U z) * W z

def factorDir (v : Config n) (β : Truncation) (W U D : ℝ × Config n → ℝ)
    (z : ℝ × Config n) :=
  β.first (U z) * probeDir v W z + W z * (β.second (U z) * D z)

omit [Fintype ι] in
theorem Probe.factor_lp (w : Probe e T W Q) (β : Truncation)
    {U : ℝ × Config n → ℝ} (a : MemLp U 2 (space n T)) :
    MemLp (factor β W U) 2 (space n T) :=
  Strong.bound_mul w.space_lp (β.first_cont.comp_aestronglyMeasurable a.aestronglyMeasurable)
    (fun _ => β.bound.choose_spec _)

omit [Fintype ι] in
theorem Probe.factorDir_lp (w : Probe e T W Q) (β : Truncation)
    {U D : ℝ × Config n → ℝ} (a : MemLp U 2 (space n T)) (b : MemLp D 2 (space n T)) (i : ι) :
    MemLp (factorDir (e i) β W U D) 2 (space n T) :=
  (Strong.bound_mul (w.first i) (β.first_cont.comp_aestronglyMeasurable a.aestronglyMeasurable)
    (fun _ => β.bound.choose_spec _)).add
    (Strong.bound_mul (Strong.bound_mul b
      (β.cont.comp_aestronglyMeasurable a.aestronglyMeasurable)
      (fun _ => β.bound₂.choose_spec _)) w.space_lp.aestronglyMeasurable w.bound.choose_spec)

theorem factor_grad (β : Truncation) (W : ℝ × Config n → ℝ)
    {U : ℝ × Config n → ℝ} (v : Config n) (t : ℝ)
    (a : ContDiff ℝ 1 (fun x => U (t,x))) (b : ContDiff ℝ 1 (fun x => W (t,x))) (x : Config n) :
    dir v (fun y => factor β W U (t,y)) x = factorDir v β W U (probeDir v U) (t,x) := by
  have k : dir v (fun y => β.first (U (t,y))) x =
      β.second (U (t,x)) * dir v (fun y => U (t,y)) x := by
    have k := (β.dd _).comp_hasFDerivAt x (a.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (β.first ∘ (fun y => U (t,y))) x v = _
    rw [k.fderiv]
    rfl
  unfold factor factorDir
  rw [dir_mul (f := fun y => β.first (U (t,y))) _ _ ((β.first_smooth.comp a).differentiable one_ne_zero)
    (b.differentiable one_ne_zero),k]

theorem Local.time_chain (h : Local e T κ C A F G u) (m : ℕ)
    (w : Probe e T W Q) (β : Truncation) :
    (∫ z, factor β W (smoothed m u) z * forcing e m A F G u z ∂space n T) =
      -(∫ z, Q z * β.val (smoothed m u z) ∂space n T) := by
  have a := h.field.smooth_lp m
  have b := forcing_lp e m h.product h.first h.scalar
  rw [integral_prod_symm (fun z => factor β W (smoothed m u) z * forcing e m A F G u z) ((w.factor_lp β a).integrable_mul b),
    integral_prod_symm (fun z => Q z * β.val (smoothed m u z)) (w.time_lp.integrable_mul (β.lp a)),← integral_neg]
  apply integral_congr_ae
  filter_upwards [time_sections a,time_sections b] with x hx kx
  have eq := h.equation _ (translate_two m x) (translate_compact m x)
  have r : Ramps T (fun t => smoothed m u (t,x)) (fun t => forcing e m A F G u (t,x)) 0 := by
    rw [show (fun t => forcing e m A F G u (t,x)) =
        fun t => action e (fun i j => A i j t) (fun i => F i t) (G t) (u t) (translate m x) from
      funext fun t => rhs_test e m (fun i j => (h.product i j).int t)
        (fun i => (h.first i).int t) (G t) x]
    exact eq
  simpa only [factor,mul_comm _ (W _)] using
    β.scalar_chain h.tp r hx kx (w.ac x) (w.zero x) (w.time x)

theorem Local.spatial_chain (h : Local e T κ C A F G u) (m : ℕ)
    (w : Probe e T W Q) (β : Truncation) (t : ℝ) :
    (∫ x, factor β W (smoothed m u) (t,x) * forcing e m A F G u (t,x)) =
    (∫ x, factor β W (smoothed m u) (t,x) * smoothed m G (t,x)) +
      ∑ i, ∫ x, factorDir (e i) β W (smoothed m u) (gradient (e i) m u) (t,x) *
        smoothedFlux e A F u i m (t,x) := by
  let V := fun x => factor β W (smoothed m u) (t,x)
  have b : ContDiff ℝ 1 (fun x => smoothed m u (t,x)) := smooth m (h.field.int t)
  have d : ContDiff ℝ 1 V := (β.first_smooth.comp b).mul (w.smooth t)
  have k : HasCompactSupport V := (w.compact t).mul_left
  have r := parts_source e d k (smooth m (h.scalar.int t)).continuous
    (flux_diff (A := fun i j => A i j t) (u := u t) (F := fun i => F i t) e m
      (fun i j => (h.product i j).int t) (fun i => (h.first i).int t))
  unfold V at r
  simp only [factor_grad β W _ t b (w.smooth t)] at r
  exact r

theorem Local.chain (h : Local e T κ C A F G u) (m : ℕ)
    (l : ∀ i, MemLp (smoothedFlux e A F u i m) 2 (space n T))
    (w : Probe e T W Q) (β : Truncation) :
    -(∫ z, Q z * β.val (smoothed m u z) ∂space n T) =
      (∫ z, factor β W (smoothed m u) z * smoothed m G z ∂space n T) +
      ∑ i, ∫ z, factorDir (e i) β W (smoothed m u) (gradient (e i) m u) z *
        smoothedFlux e A F u i m z ∂space n T := by
  have b := w.factor_lp β (h.field.smooth_lp m)
  let H (i : ι) (t : ℝ) (x : Config n) :=
    factorDir (e i) β W (smoothed m u) (gradient (e i) m u) (t,x) * smoothedFlux e A F u i m (t,x)
  have j (i) : Integrable (Function.uncurry (H i)) (space n T) :=
    (w.factorDir_lp β (h.field.smooth_lp m) (h.field.grad_lp m (e i)) i).integrable_mul (l i)
  have y (i) := integral_prod _ (j i)
  have v : Integrable (fun z => factor β W (smoothed m u) z * smoothed m G z) (space n T) :=
    b.integrable_mul (h.scalar.smooth_lp m)
  rw [← h.time_chain m w β,
    integral_prod (fun z => factor β W (smoothed m u) z * forcing e m A F G u z) (b.integrable_mul (forcing_lp e m h.product h.first h.scalar)),
    integral_prod _ v]
  change (∫ t, (∫ x, factor β W (smoothed m u) (t,x) * forcing e m A F G u (t,x)) ∂times T)
    = _ + ∑ i, ∫ z, Function.uncurry (H i) z ∂space n T
  simp_rw [y]
  rw [← integral_finsetSum Finset.univ (fun i _ => (j i).integral_prod_left),
    ← integral_add v.integral_prod_left (integrable_finsetSum Finset.univ
      fun i _ => (j i).integral_prod_left)]
  exact integral_congr_ae (ae_of_all _ fun t => h.spatial_chain m w β t)

end KacLandau.Hierarchy.Bridge.Moll
end
