import KacLandau.HierarchyEnergyWeak
import KacLandau.HierarchyTerminalLimit

/-!
# Positive levels with the final data of Lemma 4.4

Level zero has nonzero final value in general. The upper subsystem on
positive levels is closed. Extend its squared energies by zero at level
zero, where the resulting one-sided inequality is automatic.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy

variable {γ T M : ℝ} {f : Curve} {a : ScalarField} {C : Levels} {G : Gradients}

theorem positive_levels (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (e : EnergyBalance γ T f a C G)
    (bound : ∃ B : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C n t ≤ B)
    (terminal : ∀ n, 0 < n → C n T =ᵐ[law n (f T).prob] 0) :
    ∀ t ∈ Icc 0 T, ∀ n, 0 < n → C n t =ᵐ[law n (f t).prob] 0 := by
  let E (n : ℕ) := if n = 0 then (fun _ : ℝ => (0:ℝ)) else levelEnergy f C n
  obtain ⟨B,b⟩ := bound
  have c (n) : ContinuousOn (E n) (Icc 0 T) := by
    unfold E
    split
    · exact continuousOn_const
    exact e.cont n
  have cap (n) (t) (ht : t ∈ Icc 0 T) : E n t ∈ Icc 0 (max 0 B) := by
    by_cases hn : n = 0
    · simp only [E,hn,↓reduceIte]; exact ⟨le_rfl,le_max_left _ _⟩
    have eq : (fun s => min (levelEnergy f C n s) B) =ᵐ[volume.restrict (Icc 0 T)]
        levelEnergy f C n := (b n).mono fun _ hs => min_eq_left hs
    simp only [E,hn,↓reduceIte]
    exact ⟨integral_nonneg fun _ => sq_nonneg _,(min_eq_left_iff.mp
      (Measure.eqOn_of_ae_eq eq ((e.cont n).inf continuousOn_const) (e.cont n)
        (by rw [interior_Icc,closure_Ioo p.ne]) ht)).trans (le_max_right _ _)⟩
  have zero (n) : E n T = 0 := by
    by_cases hn : n = 0
    · simp [E,hn]
    simp only [E,hn,↓reduceIte]
    apply (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (e.spatial n T (right_mem_Icc.mpr p.le)).integrable_sq).mpr
    filter_upwards [terminal n (Nat.pos_of_ne_zero hn)] with x hx
    simp [hx]
  obtain ⟨l,m⟩ := interaction_control h info moment p
  have j : EnergyInequality T E (interactionRate γ f a) := by
    intro n x y hx hxy hy
    by_cases hn : n = 0
    · subst n
      simp only [E,↓reduceIte,zero_add,Nat.cast_zero,mul_zero,show (0:ℕ)+2 ≠ 0 by decide]
      exact integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
    simp only [E,hn,show n+2 ≠ 0 by omega,↓reduceIte]
    exact e.inequality l m n x y hx hxy hy
  have u := energy_uniqueness c zero cap (fun _ _ => Real.sqrt_nonneg _) l j
  intro t ht n hn
  have z := u t ht n
  simp only [E,hn.ne',↓reduceIte] at z
  have r := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (e.spatial n t ht).integrable_sq).mp z
  filter_upwards [r] with x hx
  exact sq_eq_zero_iff.mp hx

/-- In particular the first and second limiting correlations vanish,
irrespective of the mean of the one-particle test. -/
theorem vanishing_of_finalData (h : SmoothSolution γ M f a)
    (info : FiniteFisher γ (f 0)) (moment : HighMoment γ (f 0)) (p : 0 < T)
    (v : VariationalSolution γ T f a C)
    (bound : ∃ B : ℝ, ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), levelEnergy f C n t ≤ B)
    {k : ℕ} {φ : Velocity → ℝ}
    (terminal : ∀ n, C n T =ᵐ[law n (f T).prob] fun _ => finalData (f T).prob k φ n) :
    ∀ t ∈ Icc 0 T, ∀ n, 0 < n → C n t =ᵐ[law n (f t).prob] 0 := by
  apply positive_levels h info moment p (v.balance (h.reference moment).toRegular) bound
  intro n hn
  filter_upwards [terminal n] with x hx
  simpa only [finalData,hn.ne',↓reduceIte,Pi.zero_apply] using hx

end KacLandau.Hierarchy
end
