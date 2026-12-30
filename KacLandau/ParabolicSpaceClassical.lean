import KacLandau.ParabolicSpaceEnhanced

/-! # Classical solvability for every bounded smooth initial density -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {W : ℕ → ℝ → Space (Config n)} {t M : ℝ} {F : ℝ → PDF (Config n)}
    {D : (Config n → ℝ) → Config n → ℝ}

variable {P : PDF (Config n)} {S : Scheme (Config n)} {s : Scheme.Start P M}
    {r : S.Reversible} {x : Config n}

theorem nonpositive_limit {R : PDF (Config n)} (l : Scheme.Limit s r t R) (ht : t ≤ 0) :
    R.prob = P.prob := by
  have z (m) : S.count m t = 0 := Nat.floor_eq_zero.mpr
    (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg ht (S.pos m).le) zero_lt_one)
  have a := mp_of_test (μ := R.prob) (ν := P.prob) measurable_id fun w => by
    simp only [id_eq]
    rw [← l.dual,P.expect]
    have k := S.limit P.int w t
    simp only [Scheme.atTime,z,Scheme.atStep,Function.iterate_zero_apply] at k
    exact tendsto_nhds_unique k tendsto_const_nhds
  simpa using a.map_eq

theorem enhanced_of_limit (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (dp : ContDiff ℝ ∞ P.val) (b : ∀ x, P x ≤ M)
    (d : S.Consistent (regularized γ ε χ n)) (l : ∀ t, Scheme.Limit s r t (F t)) :
    ∃ U, Enhanced γ ε χ U ∧ U 0 = P.val ∧
      ∀ t, ContDiff ℝ ∞ (U t) ∧ U t =ᵐ[volume] (F t).val := by
  obtain ⟨V,h⟩ := Parabolic.strong d.dense l
  have pw := h.powers (smooth_core c) (fun _ => d.weak l)
  let U (t : ℝ) := if 0 < t then stateValue V 0 t else P.val
  have e : U 0 = P.val := by simp [U]
  have y (t : ℝ) (ht : 0 < t) : U t = stateValue V 0 t := ite_eq_left ht
  have q (t : ℝ) (ht : 0 < t) : stateValue V 0 t =ᵐ[volume] (F t).val :=
    (nearby p c nn pw ht _ 0).ae.trans (h.density _ ht)
  have j (t : ℝ) (ht : 0 < t) := reverse_of_limit d (l t) (q t ht)
  have k (t : ℝ) (ht : 0 < t) : regularized γ ε χ n (U t) = stateValue V 1 t := by
    rw [y t ht]
    exact classical_space p c nn pw ht 0
  have a (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[volume] (F t).val := by
    rcases ht.eq_or_lt with ht|ht
    · subst t
      rw [e]
      exact PDF.same (l 0).initial.symm
    rw [y _ ht]
    exact q t ht
  have sm (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ ∞ (U t) := by
    rcases ht.eq_or_lt with ht|ht
    · subst t; rw [e]; exact dp
    rw [y _ ht]
    exact spatial_smooth p c nn pw ht 0
  have cap (t : ℝ) (ht : 0 ≤ t) : ∀ x, |U t x| ≤ M :=
    continuous_cap (sm t ht).continuous (l t).cap (a t ht)
  have ev (t : ℝ) (ht : 0 < t) (x : Config n) : ∀ᶠ z in 𝓝 (t,x), 0 < z.1 :=
    continuousAt_fst.eventually (Ioi_mem_nhds ht)
  have ct : ContinuousOn (fun z : Z n => U z.1 z.2) (Ici 0 ×ˢ univ) := by
    apply close_half
    · simpa only [e] using (show Continuous (U 0) from (sm 0 le_rfl).continuous)
    · intro x
      change Tendsto _ _ (𝓝 (U 0 x))
      rw [e]
      refine (initial_value p c nn pw b dp j x).congr' ?_
      filter_upwards [here_pos x] with z hz
      exact (congrFun (y _ hz) z.2).symm
    intro t ht x
    refine (Differential.positive p c nn pw h (Differential.identity _) 0 ht x).1.congr ?_
    filter_upwards [ev t ht x] with z hz
    exact (congrFun (y _ hz) z.2).symm
  have all (t : ℝ) : ContDiff ℝ ∞ (U t) ∧ U t =ᵐ[volume] (F t).val := by
    rcases le_or_gt 0 t with ht|ht
    · exact ⟨sm _ ht,a _ ht⟩
    rw [show U t = P.val by simp [U,ht.not_gt]]
    exact ⟨dp,PDF.same (nonpositive_limit (l t) ht.le).symm⟩
  refine ⟨U,⟨fun T => ⟨ct.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl),
    ⟨M,fun _ ht => cap _ ht.1⟩,fun _ ht => (sm _ ht.1.le).of_le (by simp),?_⟩,
    sm,?_,?_,?_,?_⟩,e,all⟩
  · intro t ht x
    rw [k _ ht.1]
    refine (Differential.positive p c nn pw h (Differential.identity _) 0 ht.1 x).2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact congrFun (y _ hs) x
  · apply close_half
    · exact (regularized_all c (sm 0 le_rfl)).continuous
    · intro x
      change Tendsto _ _ (𝓝 (regularized γ ε χ n (U 0) x))
      rw [e]
      refine (initial_generator p c nn pw h b dp j x).congr' ?_
      filter_upwards [here_pos x] with z hz
      exact (congrFun (k _ hz) z.2).symm
    intro t ht x
    refine (Differential.positive p c nn pw h (Differential.identity _) 1 ht x).1.congr ?_
    filter_upwards [ev t ht x] with z hz
    exact (congrFun (k _ hz) z.2).symm
  · intro v
    apply close_half
    · exact (dir_smooth v (sm 0 le_rfl)).continuous
    · intro x
      change Tendsto _ _ (𝓝 (dir v (U 0) x))
      rw [e]
      refine (initial_gradient p c nn pw h b dp j x v).congr' ?_
      filter_upwards [here_pos x] with z hz
      rw [y _ hz]
    intro t ht x
    refine (Differential.positive p c nn pw h (Differential.first v) 0 ht x).1.congr ?_
    filter_upwards [ev t ht x] with z hz
    rw [y _ hz]
  · rintro v ⟨t,x⟩ hx
    refine ((Differential.positive p c nn pw h (Differential.first v) 1 hx.1 x).1.congr ?_).continuousWithinAt
    filter_upwards [ev t hx.1 x] with z hz
    rw [k _ hz]
  intro t ht x v
  rw [k _ ht]
  refine (Differential.positive p c nn pw h (Differential.first v) 0 ht x).2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [y _ hs]

end KacLandau.Parabolic.Interior
end
