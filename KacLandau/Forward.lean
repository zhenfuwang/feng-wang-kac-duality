import KacLandau.Reversible
import KacLandau.Exhaust
import KacLandau.Marginal

/-! # From discrete reversibility to a distributional evolution -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace KacLandau.Scheme

variable {X : Type*} [MeasureSpace X] {S : Scheme X} {P : PDF X} {C : ℝ}
  {a : Start P C} {h : S.Reversible} {t : ℝ} {F : PDF X}

theorem Start.expect (a : Start P C) (g : X → ℝ) :
    (∫ x, g x ∂P.prob) = C * pair g a.test := by
  rw [P.expect,pair,← integral_const_mul]
  refine integral_congr_ae (a.eq.mono fun x hx => ?_)
  change P x * g x = C * (g x * a.test x)
  rw [hx]; ring

theorem Start.expect_int (a : Start P C) {g : X → ℝ} (i : Integrable g) :
    Integrable g P.prob := by
  apply P.expect_int.mpr
  refine ((a.test.mul i).const_mul C).congr (a.eq.mono fun x hx => ?_)
  change C * (g x * a.test x) = P x * g x
  rw [hx]; ring

structure Limit (a : Start P C) (h : S.Reversible) (t : ℝ) (F : PDF X) : Prop where
  cap : ∀ x, F x ≤ C
  l2 : ∀ g : X → ℝ, MemLp g 2 →
    Tendsto (fun m => ∫ x, a.evolve h m t x * g x) subnet (𝓝 (∫ x, F x * g x))
  test : ∀ w : Test X, Tendsto (fun m => pair (a.evolve h m t).val w) subnet (𝓝 (pair F.val w))

theorem Start.exists_limit (a : Start P C) (h : S.Reversible) (D : Exhaust X)
    (inv : ∀ m i, S.move m (Test.ofSet (D.meas i)) = Test.ofSet (D.meas i)) (t : ℝ) :
    ∃ F : PDF X, Limit a h t F := by
  have eq (q : PDF X) (i) :
      pair q.val (Test.ofSet (D.meas i)) = ∫ x in D.sets i, q x := by
    rw [pair,← q.expect,← q.real_apply (D.meas i)]
    exact integral_indicator_one (D.meas i)
  have e (m i) := a.invariant h (fun j => inv j i) m t
  simp_rw [eq] at e
  obtain ⟨F,c,k,l⟩ := D.weak_pdf (fun m => a.evolve h m t) P a.pos.le
    (fun m => ae_of_all _ (a.cap h m t)) e
  exact ⟨F,c,k,l⟩

theorem Limit.dual (l : Limit a h t F) (w : Test X) :
    S.value P.val w t = ∫ x, w x ∂F.prob := by
  rw [F.expect]
  exact tendsto_nhds_unique (S.limit P.int w t)
    ((l.test w).congr fun m => a.dual h m t w)

theorem Limit.inv (l : Limit a h t F) (w : Test X) (hw : ∀ m, S.move m w = w) :
    (∫ x, w x ∂F.prob) = ∫ x, w x ∂P.prob := by
  rw [F.expect,P.expect]
  exact tendsto_nhds_unique (l.test w)
    (tendsto_const_nhds.congr fun m => (a.invariant h hw m t).symm)

theorem Limit.forward_l2 (l : Limit a h t F) {g : X → ℝ} (i : Integrable g) (j : MemLp g 2) :
    (∫ x, g x ∂F.prob) = C * S.value g a.test t := by
  rw [F.expect]
  exact tendsto_nhds_unique (l.l2 g j) (a.forward S h t i)

theorem Limit.forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {S : Scheme E} {P F : PDF E} {a : Start P C} {h : S.Reversible}
    (l : Limit a h t F) {g : E → ℝ} (i : Integrable g) :
    (∫ x, g x ∂F.prob) = C * S.value g a.test t := by
  obtain ⟨b⟩ := Start.exists_of_cap (P := F) a.pos (ae_of_all _ l.cap)
  rw [b.expect]
  congr 1
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨f,k,d,e⟩ := lOne_approx i (half_pos he)
  have j := d.continuous.integrable_of_hasCompactSupport (μ := volume) k
  have y := l.forward_l2 j (d.continuous.memLp_of_hasCompactSupport k)
  rw [b.expect,mul_right_inj' a.pos.ne'] at y
  refine (abs_sub_le _ (pair f b.test) _).trans ?_
  rw [zero_add,← add_halves ε]
  refine add_le_add ((pair_diff i j _).trans e) ?_
  rw [y,abs_sub_comm]
  exact (S.diff i j _ _).trans e

end KacLandau.Scheme
end
