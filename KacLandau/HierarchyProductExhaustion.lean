import KacLandau.HierarchyProductIndependent

/-! # Exhaustion by finite systems of weighted tests

The selection depends only on the reference density, the level and the time horizon.
The size of the finite family can be zero on some early strips.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M T δ t : ℝ} {f : Curve} {a : ScalarField} {n m : ℕ} {v : Levels}

structure Exhaustive (p : Positive f a) (D : System f T n) where
  u : ∀ j, Fin (D.m j) → Packet n
  eq : ∀ j i, (D.tests j i).g = (u j i).g
  independent : ∀ j, LinearIndependent ℝ (fun i => (u j i).path p)
  total : ∀ t : Time, ∀ w : Space n, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∃ c : Fin (D.m j) → ℝ, dist w (∑ i, c i • (u j i).path p t) < ε

theorem exhaustion (p : Positive f a) (tp : 0 < T) (n : ℕ) :
    ∃ D : System f T n, Nonempty (Exhaustive p D) := by
  classical
  obtain ⟨U,c,b,h,d⟩ := countable_products p n
  let _ : Countable U := c.to_subtype
  obtain ⟨m,r,j,w⟩ := enumerate (ι := U)
  choose u q using fun i : U => b i.2
  change ∀ i : U, (u i).path p = i.val at q
  let δ (i : ℕ) := T/2 * radius i
  have dp (i) : 0 < δ i := mul_pos (half_pos tp) (radius_pos _)
  have dt (i) : δ i < T := by
    have s : radius i ≤ 1 := by
      rw [radius,div_le_iff₀ (by positivity)]
      simp
    exact (mul_le_of_le_one_right (half_pos tp).le s).trans_lt (half_lt_self tp)
  have dl : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_lim.const_mul (T/2)
  refine ⟨⟨δ,m,dl,dp,dt,fun j i => (u (r j i)).window p (dp j) T⟩,
    ⟨⟨fun j i => u (r j i),fun j i => (u (r j i)).window_g p (dp j) T,?_,?_⟩⟩⟩
  · intro i
    simp only [q]
    exact h.comp _ (j i)
  · intro t v ε ep
    simp only [q]
    exact finite_spans _ (d t) _ r w v ep

variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)

include e in
theorem Exhaustive.nonsingular (j : ℕ) (t : ℝ) (ht : t ∈ Icc (D.δ j) T) :
    ((D.frames l j).gram t).det ≠ 0 :=
  frame_nonsingular p (e.u j) (e.independent j) _ (by rw [D.frame_tests]; exact e.eq j) ht

theorem Frame.distance_lift (F : Frame γ δ T f a v n m) (u : Fin m → Packet n)
    (e : ∀ i, (F.u i).g = (u i).g) (p : Positive f a)
    (s : Time) (b : Fin m → ℝ → ℝ) (k : MemLp (fun x => lift f (v n) (s,x)) 2) :
    F.distanceSq b s = dist (k.toLp _) (∑ i, b i s • (u i).path p s) ^ 2 := by
  let j := ∑ i, b i s • (u i).path p s
  have r := Lp.memLp j
  have eq : r.toLp _ = j := Lp.ext r.coeFn_toLp
  change _ = dist (k.toLp _) j ^ 2
  rw [← eq,dist_formula k r,Frame.distanceSq,normSq,← PDF.prob_tensor,PDF.expect]
  apply integral_congr_ae
  filter_upwards [sum_slice p u s (fun i => b i s)] with x hx
  change (f s).tensor n x * (v n s x - F.sol b s x)^2 =
    (√((f s).tensor n x) * v n s x - j x)^2
  rw [hx,← Real.sq_sqrt (p.tensor s.2 x).le,← mul_pow]
  simp only [Real.sq_sqrt (p.tensor s.2 x).le]
  congr 1
  rw [mul_sub]
  congr 1
  simp only [Frame.sol,Window.test,e,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := Real.sq_sqrt (p.tensor s.2 x).le
  have d := (p.tensor s.2 x).ne'
  have y := (Real.sqrt_pos.mpr (p.tensor s.2 x)).ne'
  field_simp
  ring_nf
  rw [a]
  ring

end KacLandau.Hierarchy.Bridge
end
