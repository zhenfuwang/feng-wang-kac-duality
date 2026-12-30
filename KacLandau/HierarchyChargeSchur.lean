import KacLandau.HierarchyChargeWeight

/-! # A Schur bound for the regularized charge on the weighted space -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

theorem cs {X : Type} [MeasurableSpace X] {μ : Measure X} {u v g : X → ℝ}
    (i : Integrable u μ) (j : Integrable v μ)
    (p : ∀ x, 0 ≤ u x) (q : ∀ x, 0 ≤ v x)
    (m : AEStronglyMeasurable g μ) (z : ∀ x, (g x)^2 ≤ u x * v x) :
    Integrable g μ ∧ (∫ x, g x ∂μ)^2 ≤ (∫ x, u x ∂μ) * ∫ x, v x ∂μ := by
  have r := Bridge.root_square i p
  have s := Bridge.root_square j q
  have h (x) : |g x| ≤ √(u x) * √(v x) := by
    rw [← Real.sqrt_mul (p x),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (z x)
  have b := r.integrable_mul s
  have k := b.mono' m (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h x))
  refine ⟨k,?_⟩
  have y := Bridge.Frame.pairing_bound r s
  simp only [Real.sq_sqrt (p _),Real.sq_sqrt (q _)] at y
  have t := sq_of_abs (abs_integral_le_integral_abs.trans
    ((integral_mono k.abs b h).trans ((le_abs_self _).trans y)))
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg p),Real.sq_sqrt (integral_nonneg q)] at t

def row (γ ε : ℝ) (v w : Velocity) := charge γ ε (v-w) * size w / size v

variable (s : Slice γ M L P) (e : ε ∈ Ioc 0 1)
include s e

theorem row_estimate (v : Velocity) :
    Integrable (row γ ε v) P.prob ∧ (∫ w, row γ ε v w ∂P.prob) ≤ price M L := by
  obtain ⟨i,d⟩ := charge_weight s e v
  refine ⟨i.div_const _,?_⟩
  unfold row
  rwa [integral_div,div_le_iff₀ (size_pos _)]

def work (γ ε : ℝ) (u : Velocity → ℝ) (z : Velocity × Velocity) :=
  row γ ε z.1 z.2 * u z.1 ^ 2

theorem work_nn (u : Velocity → ℝ) (x y) : 0 ≤ work γ ε u (x,y) :=
  mul_nonneg (div_nonneg (mul_nonneg (charge_bounds _ s.lo s.hi e.1).1
    (size_pos _).le) (size_pos _).le) (sq_nonneg _)

theorem work_row (u : Velocity → ℝ) (x) :
    Integrable (fun y => work γ ε u (x,y)) P.prob ∧
      (∫ y, work γ ε u (x,y) ∂P.prob) ≤ price M L * u x ^ 2 := by
  obtain ⟨j,y⟩ := row_estimate s e x
  refine ⟨j.mul_const (u x ^ 2),?_⟩
  simp only [work,integral_mul_const]
  exact mul_le_mul_of_nonneg_right y (sq_nonneg _)

omit s e in
theorem work_meas (γ ε : ℝ) {u : Velocity → ℝ} (m : Measurable u) :
    Measurable (work γ ε u) := by
  have d := size_cont.measurable
  have c := charge_meas γ ε
  unfold work row
  fun_prop

theorem work_int {u : Velocity → ℝ} (m : Measurable u) (i : MemLp u 2 P.prob) :
    Integrable (work γ ε u) (P.prob.prod P.prob) ∧
      (∫ z, work γ ε u z ∂P.prob.prod P.prob) ≤ price M L * ∫ x, u x ^ 2 ∂P.prob := by
  have a := prod_bound (μ := P.prob) (ν := P.prob) (f := work γ ε u)
    (g := fun x => price M L * u x ^ 2) (work_meas γ ε m).aestronglyMeasurable
    (fun z => work_nn s e u z.1 z.2) (i.integrable_sq.const_mul (price M L))
    (ae_of_all _ (work_row s e u))
  rw [integral_const_mul] at a
  exact a

def applyCharge (γ ε : ℝ) (P : PDF Velocity) (u : Velocity → ℝ) (x : Velocity) :=
  ∫ y, charge γ ε (x-y) * u y ∂P.prob

theorem work_schur {u : Velocity → ℝ} (m : Measurable u) {x : Velocity}
    (j : Integrable (fun y => work γ ε u (y,x)) P.prob) :
    applyCharge γ ε P u x ^ 2 ≤ price M L * ∫ y, work γ ε u (y,x) ∂P.prob := by
  obtain ⟨p,q⟩ := row_estimate s e x
  have n (w) : 0 ≤ row γ ε x w :=
    div_nonneg (mul_nonneg (charge_bounds _ s.lo s.hi e.1).1 (size_pos _).le) (size_pos _).le
  have h (y) : 0 ≤ work γ ε u (y,x) := work_nn s e u y x
  have b : Measurable (fun y => charge γ ε (x-y) * u y) :=
    (((charge_meas _ _).comp ((measurable_const (a := x)).sub measurable_id)).mul m)
  refine (cs p j n h b.aestronglyMeasurable (fun y => ?_)).2.trans
    (mul_le_mul_of_nonneg_right q (integral_nonneg h))
  simp only [work,row,charge_swap γ ε y x]
  have px := size_pos x
  have py := size_pos y
  exact le_of_eq (by field_simp)

theorem charge_schur {u : Velocity → ℝ} (m : Measurable u) (i : MemLp u 2 P.prob) :
    Integrable (fun x => applyCharge γ ε P u x ^ 2) P.prob ∧
      (∫ x, applyCharge γ ε P u x ^ 2 ∂P.prob) ≤ price M L ^ 2 * ∫ x, u x ^ 2 ∂P.prob := by
  obtain ⟨a,b⟩ := work_int s e m i
  rw [integral_prod_symm _ a] at b
  have wt : Measurable (applyCharge γ ε P u) := by
    have d : Measurable (fun z : Velocity × Velocity => charge γ ε (z.1-z.2) * u z.2) :=
      ((charge_meas _ _).comp (measurable_fst.sub measurable_snd)).mul (m.comp measurable_snd)
    exact d.stronglyMeasurable.integral_prod_right'.measurable
  have d := a.prod_left_ae.mono fun x hx => work_schur s e m (x := x) hx
  have k := a.integral_prod_right.const_mul (price M L)
  have w := k.mono_nonneg (wt.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) d
  refine ⟨w,(integral_mono_ae w k d).trans ?_⟩
  rw [integral_const_mul,sq (price M L),mul_assoc]
  exact mul_le_mul_of_nonneg_left b (price_nn s)

end KacLandau.Hierarchy.Exchange
end
