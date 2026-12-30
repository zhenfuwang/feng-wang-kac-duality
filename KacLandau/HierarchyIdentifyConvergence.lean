import KacLandau.HierarchyIdentifyTruncate
import KacLandau.HierarchyIdentifyPoint

/-! # Convergence of the diagonal term and projected rows -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {Q : ℕ → Config n → ℝ} {y ψ : Config n → ℝ}

theorem Approx.diagonal (r : Approx (law n (f t).prob) y Q) (p : Positive f a) (ht : 0 < t)
    (s : Spatial γ (f t).val) (m : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ) :
    Tendsto (fun j => localRate γ (f t) ψ (Q j)) atTop (𝓝 (localRate γ (f t) ψ y)) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨b,d⟩ := point_reg s m k i
  obtain ⟨l,e⟩ := raw_int p ht (lift_slice f (fun _ => y) t r.meas r.lp) b d
  have eq (j) := (raw_int p ht
    (lift_slice f (fun _ => Q j) t (r.measurable j) (r.mem j)) b d).2
  simp only [mul_div_assoc] at l e eq
  simp only [← e,← eq]
  exact r.pair l

theorem Approx.weighted (r : Approx (law n P.prob) y Q)
    (l : MemLp (fun x => √(P.tensor n x) * ψ x) 2 volume) :
    Tendsto (fun j => ∫ x, Q j x * ψ x ∂law n P.prob) atTop
      (𝓝 (∫ x, y x * ψ x ∂law n P.prob)) := by
  apply r.pair
  rw [← PDF.prob_tensor,PDF.expect_int]
  have b : MemLp (fun x => √(P.tensor n x) * y x) 2 volume :=
    lift_slice (fun _ => P) (fun _ => y) 0 r.meas r.lp
  refine (b.integrable_mul l).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.mul_apply,mul_mul_mul_comm (√(P.tensor n x)) (y x),
    Real.mul_self_sqrt ((P.tensor n).nonneg x)]

variable {G : Rows.Fields R} {V : ℕ → Levels}

theorem projected (p q : Fin R) (S : Labels R) (r : ∀ n, Approx (law n (f t).prob)
    (v n t) (fun j => V j n t))
    (l : ∀ k u, MemLp (fun x => lift f (G k u) (t,x)) 2 volume) :
    Tendsto (fun j => Bridge.source f G p q S (V j) t) atTop
      (𝓝 (Bridge.source f G p q S v t)) := by
  have z (k u) : Tendsto (fun j => Bridge.slice f G (V j) t k u) atTop
      (𝓝 (Bridge.slice f G v t k u)) := (r _).weighted (l k u)
  simp only [Bridge.source,Bridge.row,Scaling.limiting,Rows.termsOf,Rows.shift,Rows.keep,
    Rows.two,Rows.one,down]
  exact (((tendsto_finsetSum _ (fun i _ => z (.edge i p) (insert p (S.erase i)))).neg.sub
    (tendsto_finsetSum _ (fun i _ => z (.edge i p) S))).add
      ((z .kernel (insert p (insert q S))).const_mul _)).add
        (tendsto_finsetSum _ (fun i _ => z .score (insert p (S.erase i))))

end KacLandau.Hierarchy.Exchange.Identify
end
