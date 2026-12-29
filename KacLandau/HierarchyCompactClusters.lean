import KacLandau.HierarchyCompactWeighted
import KacLandau.HierarchyScaling

/-!
# Applying simultaneous extraction to the actual weighted cumulants

The completion by zero also works for the empty label set. It is invisible
after resampling. The joint measurability assumption is on the lifted
representative, independently of the choice of versions on null sets.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Compactness
open Cluster

variable {n N : ℕ} {B : ℝ} {ν : Measure Velocity} [IsProbabilityMeasure ν]

def extend (N : ℕ) {n : ℕ} (x : Config n) (i : Fin N) : Velocity :=
  if h : i.val < n then x ⟨i.val,h⟩ else 0

def projected (ν : Measure Velocity) (Φ : Config N → ℝ) (n : ℕ) (x : Config n) :=
  if h : n ≤ N then cumulant ν Φ (Finset.univ.image (Fin.castLE h)) (extend N x) else 0

omit [IsProbabilityMeasure ν] in
theorem projected_comp (Φ : Config N → ℝ) (p : n ≤ N) (x : Config N) :
    projected ν Φ n (x ∘ Fin.castLE p) =
      cumulant ν Φ (Finset.univ.image (Fin.castLE p)) x := by
  let s := Finset.univ.image (Fin.castLE p)
  have e : splice s (extend N (x ∘ Fin.castLE p)) x = x := by
    funext i
    by_cases hi : i ∈ s
    · rw [splice,ite_eq_left hi]
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      simp [extend]
    rw [splice,ite_eq_right hi]
  rw [projected,dite_eq_left p]
  exact (frozen ν Φ s _ x).symm.trans (congrArg _ e)

theorem projected_control {Φ : Config N → ℝ} (m : Measurable Φ) (b : ∀ x, |Φ x| ≤ B)
    (sy : ∀ (σ : Perm N) x, Φ (x ∘ σ) = Φ x) (n : ℕ) :
    let v := fun x => Scaling.weight N n * projected ν Φ n x
    Measurable v ∧ MemLp v 2 (law n ν) ∧ (∫ x, v x ^ 2 ∂law n ν) ≤ B^2 := by
  intro v
  by_cases p : n ≤ N
  · let s := Finset.univ.image (Fin.castLE p)
    have ext : Measurable (extend (n := n) N) := by
      refine Measurable.of_eval fun i => ?_
      by_cases e : i.val < n
      · simpa only [extend,e,↓reduceDIte] using
          (measurable_pi_apply (X := fun _ : Fin n => Velocity) ⟨i.val,e⟩)
      simp only [extend,e,↓reduceDIte]
      exact measurable_const
    have j : Measurable v := by
      simp only [v,projected,dite_eq_left p]
      exact measurable_const.mul ((cumulant_meas ν m s).comp ext)
    refine ⟨j,MemLp.of_bound j.aestronglyMeasurable
      (|Scaling.weight N n| * (s.powerset.card * B)) (ae_of_all _ fun x => ?_),?_⟩
    · simp only [v,Real.norm_eq_abs,abs_mul,projected,dite_eq_left p]
      exact mul_le_mul_of_nonneg_left (cumulant_bound ν m b s _) (abs_nonneg _)
    rw [← int_mp (mp_block ν (Fin.castLE_injective p)) (j.pow_const 2)]
    simp only [v, projected_comp _ p, mul_pow, integral_const_mul,Scaling.weight,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    have d := level_bound ν m b sy s
    rw [show s.card = n by simp [s,Finset.card_image_of_injective _ (Fin.castLE_injective p)]] at d
    exact d
  simpa [v,projected,p] using sq_nonneg B

abbrev Family := ∀ N, ℝ → Config N → ℝ

def scaled (f : Curve) (Φ : Family) (n N : ℕ) (t : ℝ) (x : Config n) :=
  Scaling.weight N n * projected (f t).prob (Φ N t) n x

theorem cluster_subsequence {μ : Measure ℝ} [IsFiniteMeasure μ] {f : Curve} {Φ : Family}
    (h : ∀ N, ∀ᵐ t ∂μ, Measurable (Φ N t) ∧ (∀ x, |Φ N t x| ≤ B) ∧
      ∀ (σ : Perm N) x, Φ N t (x ∘ σ) = Φ N t x)
    (m : ∀ n N, AEStronglyMeasurable (lift f (scaled f Φ n N)) (μ.prod volume)) :
    ∃ (φ : ℕ → ℕ) (v : ∀ n, ℝ → Config n → ℝ), StrictMono φ ∧ ∀ n,
      (∀ᵐ t ∂μ, MemLp (v n t) 2 (law n (f t).prob) ∧
        (∫ x, v n t x ^ 2 ∂law n (f t).prob) ≤ B^2) ∧
      ∀ g : ℝ → Config n → ℝ, MixedTest μ volume (lift f g) →
        Integrable (timePair f (v n) g) μ ∧
        Tendsto (fun j => ∫ t, timePair f (scaled f Φ n (φ j)) g t ∂μ)
          atTop (𝓝 (∫ t, timePair f (v n) g t ∂μ)) := by
  refine weighted _ fun n N => ⟨m n N,?_,?_⟩
  · filter_upwards [h N] with t ht
    obtain ⟨d,i,_⟩ := projected_control (ν := (f t).prob) ht.1 ht.2.1 ht.2.2 n
    exact lift_slice f _ _ d i
  filter_upwards [h N] with t ht
  rw [lift_mass]
  exact (projected_control ht.1 ht.2.1 ht.2.2 n).2.2

end KacLandau.Hierarchy.Compactness
end
