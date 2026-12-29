import KacLandau.HierarchyEnergyTerms

/-!
# Uniqueness for the limiting hierarchy in the energy class

The weak–strong step in the paper is formulated here as an integrated
balance. Its time primitive fixes a continuous representative of each
squared norm. The proof obtains the two kernel estimates and positivity
of the gradient contribution in space, uses Proposition 2.2 in time, and
then closes the infinite hierarchy. Deriving the balance from an arbitrary
distributional solution requires an additional regularity argument.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy

abbrev Levels := ∀ n : ℕ, ℝ → Config n → ℝ
abbrev Gradients := ∀ n : ℕ, ℝ → Fin n → Config n → Vec

def levelEnergy (f : Curve) (C : Levels) (n : ℕ) (t : ℝ) :=
  normSq (f t).prob (C n t)

def energyRate (γ : ℝ) (f : Curve) (a : ScalarField) (C : Levels) (G : Gradients)
    (n : ℕ) (t : ℝ) :=
  2 * production γ (f t).prob (directedKernel γ (f t) (a t)) (C n t) (C (n+2) t) (G n t)

/-- The energy identity after integration by parts in the five terms of
the limit equation. The two exchange terms and the spatial gradient
integrals are given explicitly by production. -/
structure EnergyBalance (γ T : ℝ) (f : Curve) (a : ScalarField) (C : Levels)
    (G : Gradients) : Prop where
  spatial : ∀ n, ∀ t ∈ Icc 0 T, MemLp (C n t) 2 (law n (f t).prob)
  gradients : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), FiniteGradient γ (f t).prob (G n t)
  time : ∀ n, IntegrableOn (energyRate γ f a C G n) (Icc 0 T)
  balance : ∀ n, ∀ t ∈ Icc 0 T, levelEnergy f C n t =
    levelEnergy f C n 0 + ∫ s in Ioc 0 t, energyRate γ f a C G n s

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {C : Levels} {G : Gradients}

theorem EnergyBalance.cont (h : EnergyBalance γ T f a C G) (n : ℕ) :
    ContinuousOn (levelEnergy f C n) (Icc 0 T) :=
  (continuousOn_const.add (intervalIntegral.continuousOn_primitive (h.time n))).congr
    (fun _ ht => h.balance n _ ht)

theorem EnergyBalance.interval (h : EnergyBalance γ T f a C G) (n : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    levelEnergy f C n x = levelEnergy f C n y +
      ∫ t in Ioc x y, -energyRate γ f a C G n t := by
  have s := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    ((h.time n).mono_set ((Ioc_subset_Ioc le_rfl (hxy.trans hy)).trans Ioc_subset_Icc_self))
    ((h.time n).mono_set ((Ioc_subset_Ioc hx hy).trans Ioc_subset_Icc_self))
  rw [Ioc_union_Ioc_eq_Ioc hx hxy] at s
  rw [h.balance n x ⟨hx,hxy.trans hy⟩,h.balance n y ⟨hx.trans hxy,hy⟩,s,integral_neg]
  ring

def interactionRate (γ : ℝ) (f : Curve) (a : ScalarField) (t : ℝ) :=
  rate (f t).prob (directedKernel γ (f t) (a t))

theorem interaction_control (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T) :
    IntegrableOn (interactionRate γ f a) (Ioc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        MemLp (directedKernel γ (f t) (a t)) 2 ((f t).prob.prod (f t).prob) := by
  obtain ⟨i,_,l⟩ := Article.proposition_2_2 h info moment p
  constructor
  · unfold interactionRate rate
    simp only [PDF.expect_pair]
    exact l
  filter_upwards [i.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t it ht
  have r := h.reference moment
  have m : Measurable (directedKernel γ (f t) (a t)) := by
    have j (k l) := ((r.profile ht.1).hess k l).cont.measurable
    have d := (r.dt.space t ht.1).measurable
    have q := (r.profile ht.1).meas γ
    unfold directedKernel directedRatio directedHessian contract score
    fun_prop
  exact (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ((f t).expect_pair_int.mpr it)

theorem EnergyBalance.inequality (h : EnergyBalance γ T f a C G)
    (l : IntegrableOn (interactionRate γ f a) (Ioc 0 T))
    (m : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      MemLp (directedKernel γ (f t) (a t)) 2 ((f t).prob.prod (f t).prob)) :
    EnergyInequality T (levelEnergy f C) (interactionRate γ f a) := by
  intro n x y hx hxy hy
  rw [h.interval n hx hxy hy]
  have sub := Ioc_subset_Ioc hx hy
  have s := sub.trans Ioc_subset_Icc_self
  have c : ContinuousOn (fun t => (3*n+2:ℝ) * levelEnergy f C n t +
      (n+2:ℝ) * levelEnergy f C (n+2) t) (Icc 0 T) :=
    (continuousOn_const.mul (h.cont n)).add (continuousOn_const.mul (h.cont _))
  have k := (l.mono_set sub).mul_continuousOn_of_subset c measurableSet_Ioc isCompact_Icc s
  refine add_le_add_right (integral_mono_ae ((h.time n).mono_set s).neg k ?_) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset sub m,
    ae_restrict_of_ae_restrict_of_subset sub (h.gradients n)] with t ht hv hg
  exact neg_le.mp (production_lower γ (G n t) hv (h.spatial n t (s ht))
    (h.spatial (n+2) t (s ht)) hg)

/-- Uniqueness with zero terminal data in the energy class of Section 4.
The bound in n is an essential bound in t. The conclusion uses the
representative specified by the balance and holds at every time. -/
theorem uniqueness_of_balance (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (e : EnergyBalance γ T f a C G)
    (bound : ∃ B : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C n t ≤ B)
    (terminal : ∀ n, C n T =ᵐ[law n (f T).prob] 0) :
    ∀ t ∈ Icc 0 T, ∀ n, C n t =ᵐ[law n (f t).prob] 0 := by
  obtain ⟨B,b⟩ := bound
  have cap (n) (t) (ht : t ∈ Icc 0 T) : levelEnergy f C n t ∈ Icc 0 B := by
    have eq : (fun s => min (levelEnergy f C n s) B) =ᵐ[volume.restrict (Icc 0 T)]
        levelEnergy f C n := (b n).mono fun _ hs => min_eq_left hs
    exact ⟨integral_nonneg fun _ => sq_nonneg _,min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq eq ((e.cont n).inf continuousOn_const) (e.cont n)
        (by rw [interior_Icc,closure_Ioo p.ne]) ht)⟩
  have zero (n) : levelEnergy f C n T = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (e.spatial n T (right_mem_Icc.mpr p.le)).integrable_sq).mpr
    filter_upwards [terminal n] with x hx
    simp [hx]
  obtain ⟨l,m⟩ := interaction_control h info moment p
  have u := energy_uniqueness (e.cont) zero cap (fun _ _ => Real.sqrt_nonneg _) l
    (e.inequality l m)
  intro t ht n
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (e.spatial n t ht).integrable_sq).mp (u t ht n)
  filter_upwards [z] with x hx
  exact sq_eq_zero_iff.mp hx

end KacLandau.Hierarchy
end
