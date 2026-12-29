import KacLandau.HierarchyInterior

/-! # Weak cluster points at a single time in the fixed Hilbert space -/


noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

variable {n : ℕ} {δ L τ : ℝ}
open scoped RealInnerProductSpace
variable {Φ : Family} {V : ℕ → Config n → ℝ} {u w : Config n → ℝ}

def SliceLimit (V : ℕ → Config n → ℝ) (w : Config n → ℝ) :=
  ∀ u : Config n → ℝ, MemLp u 2 →
    Tendsto (fun j => ∫ x, V j x * u x) subnet (𝓝 (∫ x, w x * u x))

theorem slice_cluster (h : ∀ j, MemLp (V j) 2 ∧ (∫ x, V j x ^ 2) ≤ B^2) :
    ∃ w, Measurable w ∧ MemLp w 2 ∧ (∫ x, w x ^ 2) ≤ B^2 ∧ SliceLimit V w := by
  let q (j) := (h j).1.toLp (V j)
  have b (j) : ‖q j‖ ≤ √(B^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,l2_prod]
    simpa only [sq] using (h j).2
  obtain ⟨F,l⟩ := hilbert_subnet b
  have m : ‖F‖ ≤ √(B^2) := by
    have j := le_of_tendsto' (l F).abs fun i =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at j
    rcases (norm_nonneg F).eq_or_lt with e|e
    · rw [← e]; positivity
    exact le_of_mul_le_mul_right j e
  refine ⟨F,(Lp.stronglyMeasurable _).measurable,Lp.memLp _,?_,fun g hg => ?_⟩
  · have j := pow_le_pow_left₀ (norm_nonneg _) m 2
    rw [Real.sq_sqrt (sq_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def] at j
    simpa only [Real.inner_apply,sq] using j
  have r := l (hg.toLp g)
  have e : ⟪F,hg.toLp g⟫ = ∫ x, F x * g x := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx])
  rw [e] at r
  exact r.congr fun j => l2_prod (h j).1 hg

def sequenceAt (f : Curve) (Φ : Family) (σ : ℕ → ℕ) (n : ℕ) (t : ℝ) (j : ℕ) (x : Config n) :=
  lift f (Compactness.scaled f Φ n (σ j)) (t,x)

theorem finite_slice_bound (f : Curve) (k : ℕ) (bp : 0 < B) {w : ∀ N, Test (Config N)}
    (d : IsDual γ T w W) (σ : ℕ → ℕ) (n : ℕ) (t : ℝ) (j : ℕ) :
    MemLp (sequenceAt f (physical k B W) σ n t j) 2 ∧
      (∫ x, sequenceAt f (physical k B W) σ n t j x ^ 2) ≤ (B^k)^2 := by
  have r := projected_control (ν := (f t).prob) (Φ := signed k B (W (σ j) t))
    ((measurable_const.mul (W (σ j) t).meas).sub measurable_const)
    (physical_bound k bp _) (fun ρ x => by unfold signed; rw [(d (σ j)).1]) n
  exact ⟨lift_slice f _ _ r.1 r.2.1,(lift_mass f _ _).trans_le r.2.2⟩


end KacLandau.Hierarchy.Bridge
end
