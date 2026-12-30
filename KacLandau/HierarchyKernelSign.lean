import KacLandau.HierarchyKernelDifferential

/-!
# A one-sided condition on the signed differential term

An arbitrarily small lower error along arbitrarily large projection
indices suffices. The choice of indices may depend on the starting
time of the integral. There is no absolute error term in this criterion.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T : ℝ} {f : Curve} {a : ScalarField} {n : ℕ} {v : Levels}
variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)

def System.nonnegativeTails (D : System f T n) (l : LocalLimit γ T f a v n) :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ ε : ℝ, 0 < ε →
    ∃ᶠ j in atTop, -ε ≤ ∫ s in Ioc t T, (D.frames l j).differential s

private theorem lower_kernel {μ : Measure Velocity} [IsProbabilityMeasure μ]
    {V : Velocity × Velocity → ℝ} {u : Config n → ℝ} {d : Config (n+2) → ℝ}
    (k : MemLp V 2 (μ.prod μ)) (i : MemLp u 2 (law n μ))
    (j : MemLp d 2 (law (n+2) μ)) :
    -(rate μ V * ((3*n+2) * normSq μ u + (n+2) * normSq μ d)) ≤
      2 * ((n:ℝ) * sameLevel μ V u + √(((n:ℝ)+1)*(n+2)) * higherLevel μ V u d) := by
  have x : FiniteGradient 0 μ (0 : Directions n) := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i
      have z : gradientDensity 0 (slotGradient (0 : Directions (n+1)) i) = 0 := by
        funext x
        simp [gradientDensity,slotGradient]
      rw [z]
      exact integrable_zero _ _ _
  have z : gradientTerm 0 μ (0 : Directions n) = 0 := by
    cases n <;> simp [gradientTerm,gradientDensity,slotGradient]
  simpa only [production,z,zero_add] using production_lower 0 _ k i j x

theorem growth_of_differential (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A)
    (sign : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      0 ≤ -levelEnergy f v n t / 2 - ∫ x in Ioc t T, interactions γ f a n (v n) v x) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ≤
      ∫ s in Ioc t T, budget γ f a v n s := by
  obtain ⟨i,k⟩ := interaction_control h info mom tp
  let K := interactions γ f a n (v n) v
  have a' : IntegrableOn K (Ioc 0 T) := kernel_integrable h info mom tp (m n) (m _)
    (sp n) (sp _) (cap n) (cap _) _ _
  have low : ∀ᵐ t ∂volume.restrict (Ioc 0 T), -budget γ f a v n t ≤ 2 * K t := by
    filter_upwards [k,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp n),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (sp (n+2))] with t kt it jt
    exact lower_kernel kt it jt
  filter_upwards [ae_restrict_mem measurableSet_Ioc,sign] with t ht s
  have sub : Ioc t T ⊆ Ioc 0 T := Ioc_subset_Ioc ht.1.le le_rfl
  have b := integral_mono_ae ((budget_integrable cap i n).mono_set sub).integrable.neg
    ((a'.mono_set sub).integrable.const_mul 2) (ae_restrict_of_ae_restrict_of_subset sub low)
  simp only [Pi.neg_apply,integral_neg,integral_const_mul] at b

  unfold K at b
  linarith only [b,s]

include e in
theorem Exhaustive.tail_of_sign (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A)
    (sign : D.nonnegativeTails l) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), levelEnergy f v n t ≤
      ∫ s in Ioc t T, budget γ f a v n s := by
  have tp := (D.positive 0).trans (D.lt 0)
  refine growth_of_differential h info mom tp sp m cap ?_
  let K := interactions γ f a n (v n) v
  filter_upwards [e.differential_limit l h info mom sp m cap,sign] with t r s
  have pos : 0 ≤ -levelEnergy f v n t / 2 - ∫ x in Ioc t T, K x := by
    by_contra! bad
    obtain ⟨ε,hε,lε⟩ := exists_between (neg_pos.mpr bad)
    have z := r.eventually (gt_mem_nhds (show -levelEnergy f v n t / 2 -
      (∫ x in Ioc t T, K x) < -ε by linarith))
    exact (s ε hε) (z.mono fun _ hx => not_le.mpr hx)
  exact pos

theorem vanish_of_sign (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A)
    (loc : ∀ n, 0 < n → LocalLimit γ T f a v n)
    (sign : ∀ n, ∀ hn : 0 < n, ∃ D : System f T n,
      Nonempty (Exhaustive (positive_reference h mom) D) ∧ D.nonnegativeTails (loc n hn)) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 := by
  refine vanish_of_tail h info mom tp sp cap fun n hn => ?_
  obtain ⟨D,⟨r⟩,q⟩ := sign n hn
  exact r.tail_of_sign _ h info mom sp m cap q

end KacLandau.Hierarchy.Bridge
end
