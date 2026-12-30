import KacLandau.ParabolicSpaceDensity

/-! # Classical evolution at positive times for arbitrary bounded initial data -/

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

/-- Pointwise powers of the generator of the evolution. At each positive
time the iterates are smooth in space and represent the strong time
derivatives. First and second directional derivatives commute with every
time derivative in the interior. -/
structure InteriorSolution (L : Generator (Config n)) (F : ℝ → PDF (Config n))
    (W : ℕ → ℝ → Space (Config n)) : Prop where
  smooth : ∀ r t, 0 < t → ContDiff ℝ ∞ (L^[r] (F t).val)
  agrees : ∀ r t, 0 < t → L^[r] (F t).val =ᵐ[volume] W r t
  joint : ∀ D, Differential D → ∀ r, ContinuousOn
    (fun z : ℝ × Config n => D (L^[r] (F z.1).val) z.2) (Ioi 0 ×ˢ univ)
  mixed : ∀ D, Differential D → ∀ r t, 0 < t → ∀ x,
    HasDerivAt (fun s => D (L^[r] (F s).val) x) (D (L^[r+1] (F t).val) x) t

theorem polished_limit (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (d : S.Consistent (regularized γ ε χ n)) (l : ∀ t, Scheme.Limit s r t (F t)) :
    ∃ (G : ℝ → PDF (Config n)) (V : ℕ → ℝ → Space (Config n)),
      (∀ t, Scheme.Limit s r t (G t)) ∧ Strong M G V ∧
      InteriorSolution (regularized γ ε χ n) G V := by
  obtain ⟨V,h⟩ := Parabolic.strong d.dense l
  have pw := h.powers (smooth_core c) (fun _ => d.weak l)
  have a (t : ℝ) : ∃ Q, Scheme.Limit s r t Q ∧ (0 < t → Q.val = stateValue V 0 t) := by
    by_cases ht : 0 < t
    · have j : Continuous (stateValue V 0 t) := (spatial_smooth p c nn pw ht 0).continuous
      have e : stateValue V 0 t =ᵐ[volume] (F t).val :=
        (nearby p c nn pw ht 0 0).ae.trans (h.density t ht)
      have b : ∀ x, 0 ≤ stateValue V 0 t x :=
        le_of_ae continuous_const j (e.mono fun x hx => ((F t).nonneg x).trans_eq hx.symm)
      let Q : PDF (Config n) := ⟨_,j.measurable,b,(F t).int.congr e.symm,
        (integral_congr_ae e).trans (F t).mass⟩
      exact ⟨Q,ViscousWalk.replace_limit (l t) e (fun x =>
        (le_abs_self _).trans (continuous_cap j (l t).cap e x)),fun _ => rfl⟩
    exact ⟨F t,l t,fun w => (ht w).elim⟩
  choose G g e using a
  let L := regularized γ ε χ n
  have u (r : ℕ) (t : ℝ) (ht : 0 < t) : L^[r] (G t).val = stateValue V r t := by
    induction r with
    | zero => exact e t ht
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih]
      exact classical_space p c nn pw ht r
  have w (r : ℕ) (t : ℝ) (ht : 0 < t) : L^[r] (G t).val =ᵐ[volume] V r t := by
    rw [u r t ht]
    exact (nearby p c nn pw ht r 0).ae
  refine ⟨G,V,g,⟨fun t ht => (w 0 t ht).symm,h.smooth,h.derivative,h.bound⟩,?_,w,?_,?_⟩
  · intro r t ht
    rw [u r t ht]
    exact spatial_smooth p c nn pw ht r
  · rintro D d r ⟨t,x⟩ ht
    refine ((Differential.positive p c nn pw h d r ht.1 x).1.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_fst (Ioi_mem_nhds ht.1)] with z hz
    rw [u _ _ hz]
  intro D d r t ht x
  rw [u _ t ht]
  refine (Differential.positive p c nn pw h d r ht x).2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [u _ _ hs]

/-- On any closed time slab separated from zero the solution satisfies
the bounded classical equation, including both endpoints. -/
theorem InteriorSolution.shift
    (h : InteriorSolution (regularized γ ε χ n) F W) (b : ∀ s x, F s x ≤ M)
    (ht : 0 < t) (T : ℝ) :
    ClassicalSolution γ ε χ T (fun s => (F (t+s)).val) := by
  have a (s : ℝ) (hs : 0 ≤ s) : 0 < t+s := add_pos_of_pos_of_nonneg ht hs
  have j := h.joint id (Differential.identity _) 0
  refine ⟨j.comp (f := fun z : ℝ × Config n => (t + z.1, z.2)) (by fun_prop)
    (fun z hz => ⟨a _ hz.1.1,mem_univ _⟩),⟨M,?_⟩,?_,?_⟩
  · intro s _ x
    rw [abs_of_nonneg ((F _).nonneg _)]
    exact b _ _
  · intro s hs
    exact (h.smooth 0 _ (a s hs.1.le)).of_le (by simp)
  intro s hs x
  have k := h.mixed id (Differential.identity _) 0 _ (a s hs.1.le) x
  simpa [Function.comp_def] using k.comp s ((hasDerivAt_id' s).const_add t)

end KacLandau.Parabolic.Interior
end
