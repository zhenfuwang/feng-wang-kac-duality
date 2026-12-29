import KacLandau.HierarchyTestDerivative

/-! # Joint measurability of directional derivatives

Difference quotients in a fixed direction recover each derivative,
without any time differentiability assumption.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Rows
variable {R : ℕ} {U : ℝ → Config R → ℝ} {A : ℝ}

theorem Joint.directional (m : Joint U)
    (d : ∀ t, 0 < t → Differentiable ℝ (U t)) (u : Config R) :
    Joint (fun t => dir u (U t)) := by
  let V (j : ℕ) (z : ℝ × Config R) :=
    (j:ℝ) • (U (posTime z.1) (z.2 + (j:ℝ)⁻¹ • u) - U (posTime z.1) z.2)
  refine measurable_of_tendsto_metrizable (f := V) (fun j => ?_) (tendsto_pi_nhds.mpr fun z => ?_)
  · exact (measurable_const (a := (j:ℝ))).smul ((m.comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub m)
  refine (d _ (posTime z.1).property z.2).hasFDerivAt.lim u (c := fun j : ℕ => (j:ℝ)) ?_
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

theorem smoothTest_of_jet (m : Joint U)
    (b : ∀ t, 0 < t → ∀ x, JetBound (U t) x A) : SmoothTest U := by
  have d (t) (ht : 0 < t) := (b t ht 0).smooth
  have j (u) := m.directional (fun t ht => (d t ht).differentiable (by decide)) u
  refine ⟨m,d,⟨A,fun t ht x => (b t ht x).val⟩,⟨A,fun t ht x => (b t ht x).norm₁⟩,
    ⟨A,fun t ht x => (b t ht x).norm₂⟩,fun i k a => j (kick i k (basis a)),?_⟩
  intro i k a c
  have r := (j (kick i k (basis c))).directional
    (fun t ht => (dir_d _ (d t ht)).differentiable (by decide)) (kick i k (basis a))
  unfold Joint at *
  have e (z : ℝ × Config R) := dir_dir (kick i k (basis a)) (kick i k (basis c))
    z.2 (d _ (posTime z.1).property)
  simp_rw [e] at r
  exact r

end KacLandau.Hierarchy.Rows
end
