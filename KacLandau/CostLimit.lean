import KacLandau.CostBound

/-! # The limit at points of positive pair density, and at zeros -/

noncomputable section
open Filter Finset
open scoped Topology
namespace KacLandau

theorem tendsto_pairOp (γ : ℝ) (z : Velocity) {u : ℕ → Vec} {A : ℕ → Mat} {p : Vec} {H : Mat}
    (h : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i)))
    (k : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (H i j))) :
    Tendsto (fun n => pairOp γ z (u n) (A n)) atTop (𝓝 (pairOp γ z p H)) := by
  unfold pairOp contract dot
  apply Tendsto.add
  · exact tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => (k i j).const_mul _
  exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => (h i).const_mul _)

namespace Offset

variable {u : ℕ → Offset} (l : Tendsto (fun n => (u n).ε) atTop (𝓝 0))
    {P : PDF Velocity} (a : Profile P.val) (v w : Velocity)
include l

theorem g_lim (P : PDF Velocity) (x : Velocity) :
    Tendsto (fun n => (u n).g P x) atTop (𝓝 (P x)) := by
  simpa [g] using l.const_add (P x)

theorem p_lim (i : Axis) (t : P v ≠ 0) :
    Tendsto (fun n => (u n).p P i v) atTop (𝓝 (grad P.val v i / P v)) :=
  (tendsto_const_nhds (x := dx i P.val v)).div (g_lim l P v) t

include a

theorem H_lim (i j : Axis) (t : P v ≠ 0) :
    Tendsto (fun n => (u n).H P v i j) atTop
      (𝓝 (hess P.val v i j / P v - (grad P.val v i / P v) * (grad P.val v j / P v))) := by
  simp only [H_eq _ _ _ _ a]
  exact ((tendsto_const_nhds (x := hess P.val v i j)).div (g_lim l P v) t).sub
    ((p_lim l v i t).mul (p_lim l v j t))

theorem quotient_lim (γ : ℝ) (h : P v ≠ 0) (k : P w ≠ 0) :
    Tendsto (fun n => (u n).quotient γ P v w) atTop (𝓝 (ratio γ P (v,w))) := by
  simp only [ratio,raw,div_eq_mul_inv,mul_comm _ (P v * P w)⁻¹,← scale_pairOp]
  apply tendsto_pairOp (u := fun n => (u n).gap P v w) (A := fun n => (u n).relativeH P v w)
  · intro i
    convert (p_lim l v i h).sub (p_lim l w i k) using 2 <;> try rfl
    unfold pairGrad
    field_simp
  intro i j
  have e := ((H_lim l a v i j h).add (H_lim l a w i j k)).add
    (((p_lim l v i h).sub (p_lim l w i k)).mul ((p_lim l v j h).sub (p_lim l w j k)))
  convert e using 2 <;> try rfl
  unfold pairHess
  field_simp
  ring

theorem approx_lim (γ : ℝ) (z : Velocity × Velocity) :
    Tendsto (fun n => (u n).approxCost γ P z) atTop (𝓝 (costPair γ P z)) := by
  by_cases t : P z.1 * P z.2 = 0
  · simp only [costPair,approxCost,t,zero_mul]
    exact tendsto_const_nhds
  obtain ⟨h,k⟩ := mul_ne_zero_iff.mp t
  exact ((quotient_lim l a z.1 z.2 γ h k).pow 2).const_mul _

end Offset
end KacLandau
end
