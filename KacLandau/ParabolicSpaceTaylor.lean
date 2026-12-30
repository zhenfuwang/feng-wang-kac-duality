import KacLandau.ParabolicSpacePositive

/-! # High-order small-time expansion tested against compact data -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {L : Generator (Config n)} {W : ℕ → ℝ → Space (Config n)} {t : ℝ}

def poly (k : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ Finset.range k, t^i / i.factorial * a i

theorem poly_zero (k : ℕ) (a : ℕ → ℝ) : poly (k+1) a 0 = a 0 := by
  unfold poly
  rw [Finset.sum_range_succ']
  simp

theorem poly_deriv (k : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (poly (k+1) a) (poly k (fun i => a (i+1)) t) t := by
  have e (i : ℕ) :
      HasDerivAt (fun s => s^(i+1) / (i+1).factorial * a (i+1))
        (t^i / i.factorial * a (i+1)) t := by
    have h := ((hasDerivAt_pow (i+1) t).div_const ((i+1).factorial:ℝ)).mul_const (a (i+1))
    convert! h using 1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    field_simp
  change HasDerivAt (fun s => poly (k+1) a s) _ _
  simp only [poly,Finset.sum_range_succ',pow_zero]
  exact (HasDerivAt.fun_sum (u := Finset.range k) (fun i _ => e i)).add_const
    ((1:ℝ) / (0:ℕ).factorial * a 0)

def polynomial (L : Generator (Config n)) (u : Config n → ℝ) (k : ℕ) (t : ℝ) (x : Config n) :=
  poly k (fun i => (L^[i] u) x) t

theorem CoreTest.iter (d : CoreTest u) (c : Core L) (i : ℕ) : CoreTest (L^[i] u) := by
  induction i with
  | zero => exact d
  | succ i h =>
    rw [Function.iterate_succ_apply']
    exact ⟨(c _ h.smooth h.compact).1,(c _ h.smooth h.compact).2⟩

theorem poly_cont (d : CoreTest u) (c : Core L) (k : ℕ) :
    Continuous (Function.uncurry (polynomial L u k)) := by
  unfold Function.uncurry polynomial poly
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_fst.pow i).div_const (i.factorial:ℝ)).mul
    ((d.iter c i).smooth.continuous.comp continuous_snd)

theorem poly_int (d : CoreTest u) (c : Core L) (k : ℕ) (t : ℝ) (P : PDF (Config n)) :
    (∫ x, polynomial L u k t x ∂P.prob) = poly k (fun i => ∫ x, L^[i] u x ∂P.prob) t := by
  have j (i) : Integrable (L^[i] u) P.prob := (d.iter c i).smooth.continuous.integrable_of_hasCompactSupport
    (d.iter c i).compact
  unfold polynomial poly
  rw [integral_finsetSum _ (fun i _ => (j i).const_mul _)]
  simp only [integral_const_mul]

theorem poly_law (d : CoreTest u) (c : Core L) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : PDF (Config n)} {F : ℝ → PDF (Config n)}, BoundedWeak L 1 P F →
      ∀ t ∈ Ioc (0:ℝ) 1,
        |(∫ x, u x ∂(F t).prob) - (∫ x, polynomial L u k t x ∂P.prob)| ≤ C * t^k := by
  induction k generalizing u with
  | zero =>
    obtain ⟨B,b⟩ := d.compact.exists_bound_of_continuous d.smooth.continuous
    refine ⟨B,(norm_nonneg _).trans (b 0),fun {_ F} _ t _ => ?_⟩
    simpa [polynomial,poly,Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (f := u) (μ := (F t).prob) (ae_of_all _ b)
  | succ k ih =>
    have e : CoreTest (L u) := d.iter c 1
    obtain ⟨C,b,j⟩ := ih e
    refine ⟨C,b,fun {P F} f t ht => ?_⟩
    rw [poly_int d c]
    let a (i : ℕ) := ∫ x, L^[i] u x ∂P.prob
    let U (s : ℝ) := (∫ x, u x ∂(F s).prob) - poly (k+1) a s
    let Z (s : ℝ) := (∫ x, L u x ∂(F s).prob) - poly k (fun i => a (i+1)) s
    have q := f.equation _ d.two d.compact
    have r : ContinuousOn U (Icc 0 t) := (q.1.mono (Icc_subset_Icc_right ht.2)).sub
      (fun s _ => (poly_deriv k a s).continuousAt.continuousWithinAt)
    obtain ⟨s,hs,y⟩ := exists_hasDerivAt_eq_slope U Z ht.1 r fun s hs =>
      (q.2 s ⟨hs.1,hs.2.trans_le ht.2⟩).2.sub (poly_deriv _ _ _)
    have v : U 0 = 0 := by simp [U,a,f.initial,poly_zero]
    rw [v,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at y
    have l : |Z s| ≤ C * s^k := by
      have m := j f s ⟨hs.1,hs.2.le.trans ht.2⟩
      rw [poly_int e c] at m
      simpa only [Z,a,Function.iterate_succ_apply] using m
    change |U t| ≤ _
    rw [← y,abs_mul,abs_of_pos ht.1,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (l.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.1.le hs.2.le k) b)) ht.1.le

end KacLandau.Parabolic.Interior
end
