import KacLandau.ParabolicStrong

/-! # Strong L² initial trace by reversibility and weak continuity -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {S : Scheme E} {P : PDF E} {M : ℝ}
  (a : Scheme.Start P M) (h : S.Reversible)

variable {a h} {V : ℕ → ℝ → Space E} {t : ℝ} {F : ℝ → PDF E}

def Trace (P : PDF E) (V : ℕ → ℝ → Space E) : Prop :=
  ∃ q : Space E, (q : E → ℝ) =ᵐ[volume] P.val ∧
    (∀ t > 0, ‖V 0 t‖ ≤ ‖q‖) ∧ Tendsto (V 0) (𝓝[>] 0) (𝓝 q)

theorem state_initial (a : Scheme.Start P M) (h : S.Reversible) (m : ℕ) :
    (state a h m 0 : E → ℝ) =ᵐ[volume] P.val := by
  refine (law_mem a h m 0).coeFn_toLp.trans ?_
  exact a.eq.mono fun _ hx => hx.symm

theorem norm_contraction (l : Scheme.Limit a h t (F t)) {q v : Space E}
    (q₀ : (q : E → ℝ) =ᵐ[volume] P.val) (e : (v : E → ℝ) =ᵐ[volume] (F t).val) :
    ‖v‖ ≤ ‖q‖ := by
  have z (m : ℕ) : state a h m 0 = q := Lp.ext ((state_initial a h m).trans q₀.symm)
  have b (m k : ℕ) : ‖state a h m k‖ ≤ ‖q‖ := by
    have y := ((trajectory a h).symm m).norm_anti (Nat.zero_le k)
    dsimp only at y
    rw [z] at y
    exact le_of_sq_le_sq y (norm_nonneg _)
  have y : Tendsto (fun m => ⟪state a h m (S.count m t),v⟫) subnet (𝓝 ⟪v,v⟫) := by
    have k := l.l2 _ (Lp.memLp v)
    rw [L2.inner_def,show (∫ y, inner ℝ (v y) (v y)) = ∫ y, F t y * v y from
      integral_congr_ae (e.mono fun x hx => by simp only [Real.inner_apply,hx])]
    refine k.congr fun m => ?_
    rw [L2.inner_def]
    exact integral_congr_ae ((law_mem a h m (S.count m t)).coeFn_toLp.mono fun x hx =>
      by dsimp only; rw [state,hx,Real.inner_apply]; rfl)
  have g : ⟪v,v⟫ ≤ ‖q‖ * ‖v‖ := le_of_tendsto' y fun m =>
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (b m _) (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq,sq] at g
  by_cases w : v = 0
  · simp [w]
  exact le_of_mul_le_mul_right g (norm_pos_iff.mpr w)

theorem trace (d : S.Dense) (l : ∀ s, Scheme.Limit a h s (F s)) (u : Strong M F V) :
    Trace P V := by
  let q := state a h 0 0
  have e : (q : E → ℝ) =ᵐ[volume] P.val := state_initial a h _
  have b (s : ℝ) (p : 0 < s) := norm_contraction (l s) e (u.density _ p)
  refine ⟨q,e,b,?_⟩
  have i : MemLp P.val 2 := (Lp.memLp q).ae_eq e
  have z (s : ℝ) (p : 0 < s) :
      ⟪V 0 s,q⟫ = M * S.value P.val a.test s := by
    rw [← (l s).forward_l2 P.int i,(F s).expect,L2.inner_def]
    exact integral_congr_ae (((u.density _ p).and e).mono fun x hx => by
      simp only [Real.inner_apply,hx.1,hx.2,mul_comm])
  have y : M * S.value P.val a.test 0 = ‖q‖^2 := by
    rw [S.zero P.int,← a.expect,P.expect,← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (e.mono fun x hx => by simp only [Real.inner_apply,hx])
  have k := ((d.cont P.int a.test 0 (by simp)).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)).const_mul M
  rw [y] at k
  have c : Tendsto (fun s => ⟪V 0 s,q⟫) (𝓝[>] 0) (𝓝 (‖q‖^2)) :=
    k.congr' (eventually_mem_nhdsWithin.mono fun s hs => (z s hs).symm)
  have a' : Tendsto (fun s => ‖V 0 s - q‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have v := (c.const_sub (‖q‖^2)).const_mul 2
    rw [sub_self,mul_zero] at v
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ v
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [norm_sub_sq_real]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (b s hs) 2]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using a'.sqrt)

end KacLandau.Parabolic
end
