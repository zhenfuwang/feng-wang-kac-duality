import KacLandau.HierarchyCompactLimit
import KacLandau.HierarchyEnergyFinal

/-! # The last subsequence argument of Section 4

A space-time weak limit has no canonical value at the endpoint.
The identification hypothesis specifies a variational representative
and a weak trace at the terminal time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Compactness
open Cluster

variable {γ T M B A : ℝ} {f : Curve} {a : ScalarField}
  {Φ : Family} {k n : ℕ} {φ : Velocity → ℝ}

theorem terminal_weak {ν : Measure Velocity} [IsProbabilityMeasure ν]
    (h : Integrable φ ν) (b : ∀ v, |φ v| ≤ A) (k : ℕ) (p : 0 < n)
    {u : Config n → ℝ} (j : MemLp u 2 (law n ν)) :
    Tendsto (fun N => ∫ x, terminalScaled ν k φ n N x * u x ∂law n ν) atTop (𝓝 0) := by
  have l : TendstoUniformly (terminalScaled ν k φ n) (fun _ => 0) atTop := by
    simpa only [finalData,p.ne',↓reduceIte] using lemma_4_4 h b k n
  rw [← integral_zero (Config n) ℝ (μ := law n ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖) ?_ ?_
    (j.integrable (by norm_num)).norm (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop k,eventually_ge_atTop n] with N hk hn
    exact (terminalScaled_memLp h hk hn b).aestronglyMeasurable.mul j.aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp l 1 one_pos] with N hN
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [dist_zero_left] using (hN x).le
  simpa only [zero_mul] using (l.tendsto_at x).mul_const (u x)

def TestsLimit (f : Curve) (T : ℝ) (Φ : Family) (σ : ℕ → ℕ) (v : Levels) :=
  ∀ n (g : ℝ → Config n → ℝ),
    MixedTest (volume.restrict (Icc 0 T)) volume (lift f g) →
    Tendsto (fun j => ∫ t in Icc 0 T, timePair f (scaled f Φ n (σ j)) g t) atTop
      (𝓝 (∫ t in Icc 0 T, timePair f (v n) g t))

def Identifies (γ T : ℝ) (f : Curve) (a : ScalarField) (Φ : Family)
    (k : ℕ) (φ : Velocity → ℝ) :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ v, TestsLimit f T Φ σ v →
    ∃ C : Levels, VariationalSolution γ T f a C ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), C n t =ᵐ[law n (f t).prob] v n t) ∧
      ∀ n (u : Config n → ℝ), MemLp u 2 (law n (f T).prob) →
        Tendsto (fun j => ∫ x, terminalScaled (f T).prob k φ n (σ j) x * u x ∂law n (f T).prob)
          atTop (𝓝 (∫ x, C n T x * u x ∂law n (f T).prob))

/-- All positive levels, with the binomial normalization of Lemma 2.5. -/
theorem full_sequence (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (test : Integrable φ (f T).prob) (b : ∀ v, |φ v| ≤ A)
    (bd : ∀ N, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Measurable (Φ N t) ∧ (∀ x, |Φ N t x| ≤ B) ∧
      ∀ (ρ : Perm N) x, Φ N t (x ∘ ρ) = Φ N t x)
    (m : ∀ r N, AEStronglyMeasurable (lift f (scaled f Φ r N))
      ((volume.restrict (Icc 0 T)).prod volume))
    (idn : Identifies γ T f a Φ k φ) (hn : 0 < n)
    (g : ℝ → Config n → ℝ)
    (j : MixedTest (volume.restrict (Icc 0 T)) volume (lift f g)) :
    Tendsto (fun N => ∫ t in Icc 0 T, timePair f (scaled f Φ n N) g t) atTop (𝓝 0) := by
  by_contra bad
  obtain ⟨s,hs,r⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨ψ,e,y⟩ := extraction_of_frequently_atTop r
  obtain ⟨θ,v,q,d⟩ := weighted (fun r i => scaled f Φ r (ψ i))
    (μ := volume.restrict (Icc 0 T)) (f := f) (B := B) (by
      intro r i
      refine ⟨m _ _,?_,?_⟩
      · filter_upwards [bd (ψ i)] with t ht
        obtain ⟨me,lp,_⟩ := projected_control (ν := (f t).prob) ht.1 ht.2.1 ht.2.2 r
        exact lift_slice f _ _ me lp
      filter_upwards [bd (ψ i)] with t ht
      rw [lift_mass]
      exact (projected_control ht.1 ht.2.1 ht.2.2 r).2.2)
  obtain ⟨C,u,eq,z⟩ := idn _ (e.comp q) v fun r w i => ((d r).2 w i).2
  have bound : ∃ D : ℝ, ∀ r, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C r t ≤ D := by
    refine ⟨B^2,fun r => ?_⟩
    filter_upwards [(d r).1,eq r] with t ht et
    exact (integral_congr_ae (et.pow_const 2)).trans_le ht.2
  have final (r : ℕ) (pr : 0 < r) : C r T =ᵐ[law r (f T).prob] 0 := by
    have i := u.spatial r T ⟨p.le,le_rfl⟩
    have L := tendsto_nhds_unique (z r _ i)
      ((terminal_weak test b k pr i).comp (e.comp q).tendsto_atTop)
    simp only [← sq] at L
    have zero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i.integrable_sq).mp L
    filter_upwards [zero] with x hx
    exact sq_eq_zero_iff.mp hx
  have zero := positive_levels h info moment p (u.balance (h.reference moment).toRegular)
    bound final
  have a0 : (∫ t in Icc 0 T, timePair f (v n) g t) = 0 := by
    conv_rhs => rw [← integral_zero ℝ ℝ (μ := volume.restrict (Icc 0 T))]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,eq n] with t ht et
    unfold timePair
    rw [← integral_zero (Config n) ℝ (μ := law n (f t).prob)]
    refine integral_congr_ae ?_
    filter_upwards [et.symm.trans (zero t ht n hn)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  have c := ((d n).2 g j).2
  rw [a0] at c
  obtain ⟨i,hi⟩ := (c.eventually_mem hs).exists
  exact y (θ i) hi

end KacLandau.Hierarchy.Compactness
end
