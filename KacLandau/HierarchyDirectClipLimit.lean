import KacLandau.HierarchyDirectDiscount

/-! # Strong convergence of the energy test and convergence of the full source -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}

theorem test_strong (P : PDF Velocity) (i : MemLp φ 2 (law (n+1) P.prob)) :
    Strong (law (n+1) P.prob) (fun k => test k φ) φ := by
  refine ⟨fun k => (Exchange.test_lp P i k).1,i,?_⟩
  have r (x : Config (n+1)) : Tendsto (fun k => test k φ x) atTop (𝓝 (φ x)) := by
    have d : Tendsto (fun k => den k (φ x)) atTop (𝓝 1) := by
      simpa only [den,zero_mul,add_zero,Real.sqrt_one] using!
        ((radius_lim.mul_const (φ x ^ 2)).const_add 1).sqrt
    have c : Tendsto (fun k => cutoff k x) atTop (𝓝 1) := by
      simpa only [mul_one] using Barrier.Entropy.cutoff_limit x 1
    simpa only [div_one,one_mul] using!
      c.mul ((tendsto_const_nhds (x := φ x)).div d one_ne_zero)
  have q := tendsto_integral_of_dominated_convergence (μ := law (n+1) P.prob)
    (F := fun k x => (test k φ x - φ x)^2) (f := fun _ => (0:ℝ))
    (fun x => 4 * φ x^2)
    (fun k => (((Exchange.test_lp P i k).1.sub i).integrable_sq).aestronglyMeasurable)
    (i.integrable_sq.const_mul _) (fun k => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (test k φ x + φ x),
        show (test k φ x)^2 ≤ (φ x)^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_le k φ x) 2])
    (ae_of_all _ fun x => by simpa using ((r x).sub_const (φ x)).pow 2)
  rw [integral_zero] at q
  exact q

theorem source_limit {d : Config (n+1+2) → ℝ} (s : Good γ M L P b) (m : Measurable φ)
    (i : MemLp φ 2 (law (n+1) P.prob)) (j : MemLp d 2 (law (n+1+2) P.prob))
    (u : normSq P.prob φ ≤ A^2) (v : normSq P.prob d ≤ A^2) :
    Tendsto (fun k => source γ P b φ (test k φ) d) atTop (𝓝 (source γ P b φ φ d)) := by
  have e (k) : source γ P b φ (test k φ) d - source γ P b φ φ d =
      source γ P b φ (test k φ - φ) d := by
    rw [source_linear s m i j (((test_strong P i).lp k).sub i) i 1
      (show test k φ =ᵐ[law (n+1) P.prob] fun x => 1 * (test k φ - φ) x + φ x
        from ae_of_all _ fun _ => by simp),one_mul,add_sub_cancel_right]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := (test_strong P i).tendsto.sqrt
  rw [Real.sqrt_zero] at t
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (Real.norm_eq_abs _).le.trans ((congrArg (fun z : ℝ => |z|) (e k)).le.trans (source_norm s m i (((test_strong P i).lp k).sub i) j u v))) ?_
  simpa only [mul_zero] using! t.const_mul (control γ M L P b * ((2*(((n+1:ℕ):ℝ))+2)*|A|))

theorem correction_limit (s : Good γ M L P b) (m : Measurable φ)
    (i : MemLp φ 2 (law (n+1) P.prob)) :
    Tendsto (correction γ M L P b φ) atTop (𝓝 (exchange γ P b φ)) := by
  have u := radius_lim.sqrt
  rw [Real.sqrt_zero] at u
  have q := exchange_limit s (fun k => test_m k m) m (test_strong P i)
  simpa only [add_zero,zero_mul,zero_add,div_one] using!
    ((((radius_lim.add u).mul_const (expense (n+1) M L)).add q).div
      (u.const_add 1) (by norm_num))

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
