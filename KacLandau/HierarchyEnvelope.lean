import KacLandau.HierarchyFourteen

/-! # The local Coulomb majorant

The local drift bound is integrable in either variable, uniformly in
the other variable and in time. This also controls its conditional
expectation when one or both endpoints are absent. -/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Rows
variable {P : PDF Velocity} {M : ℝ} {R : ℕ} {i j : Fin R}

def major (v w : Velocity) := 1 + singular (v-w)
def sizeBound (M : ℝ) := 1 + M * ∫ z, singular z

theorem major_symm (v w) : major v w = major w v := by
  unfold major
  simp [singular,localPow,Set.indicator,Metric.mem_ball,norm_sub_rev v w]

theorem major_one (r : Rapid P.val) (b : ∀ᵐ x, P x ≤ M) (v : Velocity) :
    Integrable (major v) P.prob ∧ (∫ w, major v w ∂P.prob) ≤ sizeBound M := by
  have a := singular_mild.inner_int r v
  refine ⟨(integrable_const (1:ℝ)).add a,?_⟩
  unfold major
  rw [integral_add (integrable_const _) a,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (PDF.local_le b singular_int singular_nn v)

theorem major_pair (r : Rapid P.val) (b : ∀ᵐ x, P x ≤ M) (d : i ≠ j) :
    Integrable (fun x : Config R => major (x i) (x j)) (law R P.prob) ∧
      (∫ x, major (x i) (x j) ∂law R P.prob) ≤ sizeBound M := by
  let g (z : Velocity × Velocity) := major z.1 z.2
  have a : Integrable g (P.prob.prod P.prob) := by
    simpa only [g,major,mul_one] using (integrable_const (1:ℝ)).fun_add
      (singular_mild.pair r (growth_const (1:ℝ)))
  refine ⟨(mp_pair P.prob d).integrable_comp_of_integrable a, (mp_int (mp_pair P.prob d) a).trans_le ?_⟩
  rw [integral_prod _ a]
  simpa using integral_mono a.integral_prod_left (integrable_const (sizeBound M))
    (fun v => (major_one r b v).2)

theorem major_fill (r : Rapid P.val) (b : ∀ᵐ x, P x ≤ M) (d : i ≠ j)
    (u : Labels R) (hj : j ∉ u) (x : Config u.card) :
    Integrable (fun y => major (fill u x y i) (fill u x y j)) (law R P.prob) ∧
      (∫ y, major (fill u x y i) (fill u x y j) ∂law R P.prob) ≤ sizeBound M := by
  by_cases hi : i ∈ u
  · simp only [fill,hi,hj,↓reduceDIte]
    obtain ⟨a,c⟩ := major_one r b (x ((u.orderIsoOfFin rfl).symm ⟨i,hi⟩))
    exact ⟨(mp_eval P.prob j).integrable_comp_of_integrable a,(mp_int (mp_eval P.prob j) a).trans_le c⟩
  simpa only [fill,hi,hj,↓reduceDIte] using major_pair r b d

variable {T : ℝ} {f : Curve} {a : ScalarField} {J : ℝ → Config R → ℝ}

theorem average_major (h : Regular f a) (d : i ≠ j) (u : Labels R) (hj : j ∉ u)
    (m : Joint J) {C : ℝ} (cn : 0 ≤ C)
    (bd : ∀ t, 0 < t → ∀ x, |J t x| ≤ C * major (x i) (x j)) :
    Square f T (avg f u J) := by
  obtain ⟨M,_,b⟩ := h.cap
  have y := joint_avg h u m
  let B := C * sizeBound M
  have ub (t : ℝ) (ht : 0 < t) (x : Config u.card) : ‖avg f u J t x‖ ≤ B := by
    obtain ⟨r,s⟩ := major_fill (h.rap.at_time ht) (b _ ht.le) d u hj x
    refine (norm_integral_le_of_norm_le (r.const_mul C) (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).le.trans (bd t ht (fill u x z)))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left s cn
  have k (t : ℝ) (ht : 0 < t) : MemLp (avg f u J t) 2 (law u.card (f t).prob) :=
    MemLp.of_bound (y.at_time ht).aestronglyMeasurable B (ae_of_all _ (ub t ht))
  refine square_of_bound h y ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => k t ht.1)
    (B := fun _ => B^2) (integrableOn_const measure_Ioc_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa using integral_mono (k t ht.1).integrable_sq (integrable_const (B^2))
    (fun x => sq_le_sq.mpr ((Real.norm_eq_abs _).symm.le.trans
      ((ub t ht.1 x).trans (le_abs_self B))))

theorem square_major (h : Regular f a) (d : i ≠ j) (m : Joint J) {C : ℝ} (cn : 0 ≤ C)
    (bd : ∀ t, 0 < t → ∀ x, J t x ^ 2 ≤ C * major (x i) (x j)) :
    Square f T J := by
  obtain ⟨M,_,b⟩ := h.cap
  have l (t : ℝ) (ht : 0 < t) :
      MemLp (J t) 2 (law R (f t).prob) ∧
      (∫ x, J t x ^ 2 ∂law R (f t).prob) ≤ C * sizeBound M := by
    obtain ⟨r,s⟩ := major_pair (h.rap.at_time ht) (b _ ht.le) d
    have u := (r.const_mul C).mono_nonneg ((m.at_time ht).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (bd t ht))
    refine ⟨(memLp_two_iff_integrable_sq (m.at_time ht).aestronglyMeasurable).mpr u,
      (integral_mono u (r.const_mul C) (bd t ht)).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left s cn
  exact square_of_bound h m ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (l t ht.1).1)
    (B := fun _ => C * sizeBound M) (integrableOn_const measure_Ioc_lt_top.ne)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (l t ht.1).2)

end KacLandau.Hierarchy.Rows
end
