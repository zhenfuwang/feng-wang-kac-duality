import KacLandau.Article

/-!
# Finiteness and the ordinary transport formula

These consequences of the equations make explicit that the entropy integrals
exist and that *all* couplings in the two-Wasserstein formula have finite cost.
Only particle numbers at least k are needed for the marginal formula.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau

variable {n k : ℕ} {P Q : PDF (Config k)}

theorem NormalSystem.cost (u : NormalSystem P) (v : NormalSystem Q)
    (π : Measure (Config k × Config k)) (c : Couples π P.prob Q.prob) :
    Integrable sqCost π ∧ (∫ z, sqCost z ∂π) ≤ 12 * k := by
  have q := c.finite_cost (c := sqCost) (by unfold sqCost; fun_prop)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) sqCost_le u.energy_int v.energy_int
  rw [u.energy_eq,v.energy_eq] at q
  exact ⟨q.1, q.2.trans_eq (by ring)⟩

theorem NormalSystem.transport_formula (u : NormalSystem P) (v : NormalSystem Q) :
    wasserstein₂ P Q =
      √(sInf {r : ℝ | ∃ π : Measure (Config k × Config k),
        MeasurePreserving Prod.fst π P.prob ∧ MeasurePreserving Prod.snd π Q.prob ∧
        r = ∫ z, ∑ i, ‖z.1 i - z.2 i‖ ^ 2 ∂π}) := by
  unfold wasserstein₂ transport
  congr 2
  ext r
  exact ⟨fun ⟨π,h,_,e⟩ => ⟨π,h.fst,h.snd,e⟩,
    fun ⟨π,h,g,e⟩ => ⟨π,⟨h,g⟩,(u.cost v π ⟨h,g⟩).1,e⟩⟩

namespace Article

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}
    (h : SmoothSolution γ M f a) (sys : CbFamily γ T (f 0) F) (p : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T)
include h sys p ht

theorem finite_system (n : ℕ) :
    NormalSystem (F n t) ∧ Exchangeable (F n t).prob ∧ (∀ᵐ x, F n t x ≤ M^n) := by
  have y := (sys.master h.lower h.upper p).selected h.lower h.upper
    (h.normal 0 le_rfl) h.one h.initial_cap n t ht
  exact ⟨y.norm, y.symm, y.cap⟩

theorem entropy_integrable (n : ℕ) :
    Integrable (fun x => F n t x * Real.log (F n t x)) ∧ Integrable (fun x => f t x * Real.log (f t x)) := by
  have e := finite_system h sys p ht n
  have y := PDF.tensor_exp (gaussian_int 1 one_pos) (le_max_right (1:ℝ) _) n
  exact ⟨(F n t).expect_int.mp ((F n t).log_int (one_le_pow₀ h.one) e.2.2
    energy_nn e.1.energy_int (by simpa [energy] using y.1)),
    (f t).expect_int.mp ((h.normal _ ht.1).log_int h.one (h.cap_all _ ht.1))⟩

theorem marginal_energy (hn : k ≤ n) :
    NormalSystem ((F n t).marginal (f t) k) ∧ NormalSystem ((f t).tensor k) :=
  ⟨(finite_system h sys p ht n).1.first (f t) hn, (h.normal _ ht.1).tensor _⟩

theorem couplings (hn : k ≤ n) :
    (∃ π, Couples π ((F n t).marginal (f t) k).prob ((f t).tensor k).prob) ∧
    ∀ π, Couples π ((F n t).marginal (f t) k).prob ((f t).tensor k).prob →
      Integrable sqCost π ∧ (∫ z, sqCost z ∂π) ≤ 12 * k := by
  obtain ⟨u,v⟩ := marginal_energy h sys p ht hn
  exact ⟨Couples.exists_of_mass _ _ (by simp),u.cost v⟩

end Article
end KacLandau
end
