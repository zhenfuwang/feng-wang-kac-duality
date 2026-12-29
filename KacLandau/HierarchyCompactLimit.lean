import KacLandau.HierarchyCompactClusters

/-!
# The two normalizations of Lemma 2.5

Pass from the binomial normalization to the power normalization on the
same subsequence, using the adjacent-level binomial identity.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KacLandau.Hierarchy.Compactness
open Cluster

def factor (n N : ℕ) := (N:ℝ)^n / (N.choose n : ℝ)

theorem factor_limit (n : ℕ) : Tendsto (factor n) atTop (𝓝 (n.factorial:ℝ)) := by
  induction n with
  | zero => unfold factor; simp
  | succ n ih =>
    have q := (ih.mul_const ((n:ℝ)+1)).div (Scaling.remaining_limit n) one_ne_zero
    rw [div_one,mul_comm] at q
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    refine q.congr' ?_
    filter_upwards [eventually_ge_atTop (n+1)] with N hN
    have a : (0:ℝ)<(N.choose n :ℝ) := by exact_mod_cast Nat.choose_pos (show n ≤ N by omega)
    have b : (0:ℝ)<(N.choose (n+1) :ℝ) := by exact_mod_cast Nat.choose_pos hN
    have p : (0:ℝ)<N := by exact_mod_cast (show 0 < N by omega)
    have d : (0:ℝ)< (N:ℝ)-n := sub_pos.mpr (by exact_mod_cast (show n < N by omega))
    have e := Scaling.adjacent (show n ≤ N by omega)
    unfold Scaling.weight at e
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at e
    rw [Pi.div_apply]
    unfold factor Scaling.remaining
    rw [pow_succ]
    field_simp
    linarith only [e]

theorem lemma_2_5 {μ : Measure ℝ} [IsFiniteMeasure μ] {f : Curve} {Φ : Family} {B : ℝ}
    (h : ∀ N, ∀ᵐ t ∂μ, Measurable (Φ N t) ∧ (∀ x, |Φ N t x| ≤ B) ∧
      ∀ (σ : Perm N) x, Φ N t (x ∘ σ) = Φ N t x)
    (m : ∀ n N, AEStronglyMeasurable (lift f (scaled f Φ n N)) (μ.prod volume)) :
    ∃ (φ : ℕ → ℕ) (v : ∀ n, ℝ → Config n → ℝ), StrictMono φ ∧ ∀ n,
      (∀ᵐ t ∂μ, MemLp (v n t) 2 (law n (f t).prob) ∧
        (∫ x, v n t x ^ 2 ∂law n (f t).prob) ≤ B^2) ∧
      ∀ g : ℝ → Config n → ℝ, MixedTest μ volume (lift f g) →
        Integrable (timePair f (v n) g) μ ∧
        Tendsto (fun j => ∫ t, timePair f (scaled f Φ n (φ j)) g t ∂μ)
          atTop (𝓝 (∫ t, timePair f (v n) g t ∂μ)) ∧
        Tendsto (fun j => √((φ j:ℝ)^n) *
          ∫ t, timePair f (fun s => projected (f s).prob (Φ (φ j) s) n) g t ∂μ)
          atTop (𝓝 (√(n.factorial : ℝ) * ∫ t, timePair f (v n) g t ∂μ)) := by
  obtain ⟨φ,v,p,l⟩ := cluster_subsequence h m
  refine ⟨φ,v,p,fun n => ⟨(l n).1,fun g hg => ?_⟩⟩
  obtain ⟨i,d⟩ := (l n).2 g hg
  refine ⟨i,d,(((factor_limit n).sqrt.comp p.tendsto_atTop).mul d).congr' ?_⟩
  filter_upwards [p.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
  simp only [Function.comp_apply, factor,Real.sqrt_div (show 0 ≤ ((φ j:ℝ)^n) by positivity),
    timePair,scaled,mul_assoc,integral_const_mul]
  have e := (Scaling.weight_pos hj).ne'
  unfold Scaling.weight at *
  rw [← mul_assoc, div_mul_cancel₀ _ e]

end KacLandau.Hierarchy.Compactness
end
