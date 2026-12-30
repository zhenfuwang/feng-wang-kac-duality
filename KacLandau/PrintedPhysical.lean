import KacLandau.PrintedFamily
import KacLandau.PrintedTransferFinite
import KacLandau.PrintedTail
import KacLandau.PrintedJumpBounds

/-! # A strict increase for the exact physical initial condition

Both the normalization of the spatial dilation and the background in
the initial condition are retained. Comparison propagates positivity,
and entropy dissipation gives a witness with finite Fisher information.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

variable {b ε t : ℝ} {P η : PDF Velocity} {k : Kernel η}
  {p q : Velocity → ℝ} {G F : Path} {χ : ℝ → ℝ}

theorem step_cut (h : b ∈ Ioc (0:ℝ) 1) : Cut (step b) :=
  ⟨step_smooth b,step_truncation h,step_zero b,step_bounded h⟩

theorem initial_upper (c : Cut χ) (P : PDF Velocity) (k : Kernel η) (s : 0 < ε) :
    ∃ C > 0, ∀ v, initial χ P k s v ≤ C * Real.exp (-(‖v‖^2)) := by
  obtain ⟨M,m,r⟩ := convolved_bounded k P s
  let R := (2/ε)^2
  refine ⟨(M+ε) * Real.exp R,by positivity,fun v => ?_⟩
  rw [initial,printedInitial,mul_assoc,← Real.exp_add]
  have w := Real.exp_pos (-(‖v‖^2))
  have u := blend c.trunc (ε * ‖v‖) _ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖v‖)))
  refine mul_le_mul (add_le_add_left (r v) _) ?_ (w.le.trans u.1) (by positivity)
  by_cases h : 2 ≤ ε * ‖v‖
  · rw [c.trunc.far _ h,sub_self,zero_add,one_mul]
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_left (sq_nonneg _))
  have a : ‖v‖ ≤ 2 / ε := (le_div_iff₀ s).mpr (by rw [mul_comm]; exact (not_le.mp h).le)
  refine u.2.trans (Real.one_le_exp_iff.mpr ?_)
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) a 2)

private theorem product_exp (C : ℝ) (x : Plane) :
    C^2 * Real.exp (-energy x) =
      (C * Real.exp (-(‖x 0‖^2))) * (C * Real.exp (-(‖x 1‖^2))) := by
  rw [energy,KacLandau.total,Fin.sum_univ_two,neg_add,Real.exp_add,kinetic,kinetic]
  ring

theorem initial_sandwich (c : Cut χ) (P : PDF Velocity) (k : Kernel η) (s : 0 < ε) :
    ∃ B > 0, ∀ x, ε^2 * Real.exp (-energy x) ≤ prod (initial χ P k s) x ∧
      prod (initial χ P k s) x ≤ B * Real.exp (-energy x) := by
  obtain ⟨C,u,r⟩ := initial_upper c P k s
  have m := initial_lower c P k s
  refine ⟨C^2,by positivity,fun x => ?_⟩
  rw [product_exp,product_exp,prod]
  exact ⟨mul_le_mul (m _) (m _) (by positivity)
    ((mul_pos s (Real.exp_pos _)).le.trans (m _)),
    mul_le_mul (r _) (r _) ((mul_pos s (Real.exp_pos _)).le.trans (m _)) (by positivity)⟩

theorem initial_rescaling (s : 0 < ε)
    (eq : ∀ x, p x + q x = ε^3 * convolved k P s (ε • x)) (b : ℝ) (x : Plane) :
    prod (full b ε p q) x = ε^6 * prod (initial (step b) P k s) (ε • x) := by
  have e (v : Velocity) : full b ε p q v = ε^3 * initial (step b) P k s (ε • v) := by
    rw [full,eq,initial,printedInitial,V,norm_smul,Real.norm_of_nonneg s.le,mul_pow,
      ← mul_assoc ε ε,← sq ε]
    ring
  rw [prod,prod,e,e,Pi.smul_apply,Pi.smul_apply]
  ring

/-- An increase of the scaled solution yields an increase between two
finite classical Fisher integrals along the physical solution. -/
theorem physical_increase (h : b ∈ Ioc (0:ℝ) 1) (s : 0 < b^6)
    (eq : ∀ x, p x + q x = (b^6)^3 * convolved k P s ((b^6) • x))
    (u : Scaled b G) (v : G 0 = prod (full b (b^6) p q))
    (f : Flow (-3) (b^6) (step b) F) (w : F 0 = prod (initial (step b) P k s))
    (t0 : 0 < t) (inc : rawFisher (G 0) < rawFisher (G t)) :
    (∀ t ≥ 0, ∀ x, 0 < F t x) ∧ ∃ r ∈ Ioo 0 ((b^6)^3*t),
      rawFisher (F 0) < rawFisher (F r) ∧ rawFisher (F r) < ⊤ := by
  have init (x : Plane) : G 0 x = (b^6)^6 * F 0 ((b^6) • x) := by
    rw [v,w]
    exact initial_rescaling s eq b x
  have j := transfer_increase h u f init t0 inc
  obtain ⟨B,m,a⟩ := initial_sandwich (step_cut h) P k s
  rw [← w] at a
  have z := flow_positive f s (fun r => (step_unit h r).1) (pow_pos s 2) (fun x => (a x).1)
  have i := flow_energy f m (fun x => (a x).2)
  exact ⟨z,finite_earlier h f i z (mul_pos (pow_pos s 3) t0) j⟩

end KacLandau.Appendix.Printed
end
