import KacLandau.PrintedPay
import KacLandau.PrintedLossPoint

/-! # Propagation of the baseline Fisher payoff -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed

open MaxwellMolecules JointFisher

theorem field_int {f : Plane → ℝ} (d : Continuous f) (w : Field 2) :
    Integrable (fun x => f x * integrand w x) :=
  (d.mul (integrand_cont w)).integrable_of_hasCompactSupport
    ((integrand_support w).mul_left)

theorem baseline_loss (A D K : ℝ) (a : 1 ≤ A) (d : 0 < D) (k : 2*A+2 ≤ K) :
    ∃ C > 0, ∀ {b ρ T : ℝ} {G : Path} {R p q : Velocity → ℝ},
      ρ ∈ Ioc (0:ℝ) 1 → b ∈ Ioc (0:ℝ) 1 → 0 < T → 2*(b^6)^2*T ≤ 1 →
      Packet ρ (b^6) A p q → Scaled b G → G 0 = prod R → (∀ x, 0 < R x) →
      (∀ x, R x ≤ p x + D*(b^6)^4) → ∀ w : Field 2, w.val = base p K (b^6) →
      ∀ t ∈ Icc 0 T, (∫ x, G 0 x * integrand w x) ≤
        (∫ x, G t x * integrand w x) + C*T / ρ^8 := by
  obtain ⟨H,u,ctrl⟩ := pay_control A K a
  obtain ⟨B,v,volumeBound⟩ := op_integral_bound A a
  obtain ⟨M,y,loss⟩ := weak_loss A D a d
  let J := 10000 * H * (1+B)
  have j : 0 < J := by unfold J; positivity
  refine ⟨6 * M * J,by positivity,?_⟩
  intro b ρ T G R p q r e τ z h f i l g w eq t ht
  have s : b^6 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos e.1 _,pow_le_one₀ e.1.le e.2⟩
  have r0 := r.1
  have c (o : Index 2) : (∫ x, G 0 x * pay p K (b^6) o x) ≤
      (∫ x, G t x * pay p K (b^6) o x) + M*(J/ρ^8)*T := by
    have m := @loss b T G R e τ z f i l
      (fun x => (g x).trans (add_le_add_left (h.cap x) _))
      (fun x hx => by simpa [h.away x hx] using g x) (pay p K (b^6) o) (J/ρ^8)
    have L : 0 < H/ρ^8 := by positivity
    have C := (h.pay_smooth s.1 K o).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
    have S := h.pay_compact s.1 K o
    obtain ⟨c₁,c₂,c₃⟩ := op_pointwise a k e L C (ctrl r s h o) o.1 (h.pay_zero o)
    have c₄ := volumeBound e (show 0 < 10000*(H/ρ^8) by positivity) C S o.1 c₂ c₃
    refine m (show 0 < J/ρ^8 by positivity) C S (fun x => (c₁ x).trans ?_) (c₄.trans ?_) t ht
    · unfold J; field_simp; linarith
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold J; field_simp; linarith
  have integral_sum (s : ℝ) (hs : 0 ≤ s) : (∫ x, G s x * integrand w x) =
      ∑ o, ∫ x, G s x * pay p K (b^6) o x := by
    simp only [base_integrand eq,Finset.mul_sum]
    exact integral_finsetSum _ (fun o _ =>
      ((f.smooth s hs).continuous.mul (h.pay_smooth (pow_pos e.1 _) K o).continuous
        ).integrable_of_hasCompactSupport (h.pay_compact (pow_pos e.1 _) K o).mul_left)
  rw [integral_sum 0 le_rfl, integral_sum t ht.1]
  refine (Finset.sum_le_sum (fun o _ => c o)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Index,Axis]
  ring

theorem disjoint_tests {F : Plane → ℝ} (d : ContDiff ℝ 1 F) (i : Integrable F)
    (n : ∀ x, 0 ≤ F x) (m : 0 < ∫ x, F x) (v w : Field 2)
    (z : ∀ x, v.val x = 0 ∨ w.val x = 0) :
    ENNReal.ofReal ((∫ x, F x * integrand v x) + (∫ x, F x * integrand w x)) ≤
      rawFisher F := by
  let u : Field 2 := ⟨fun x => v.val x + w.val x,v.smooth.add w.smooth,v.support.add w.support⟩
  have a (x : Plane) : integrand u x = integrand v x + integrand w x := by
    have g : div u x = div v x + div w x := by
      unfold div
      have y : fderiv ℝ u.val x = fderiv ℝ v.val x + fderiv ℝ w.val x :=
        fderiv_fun_add (v.smooth.differentiable (by decide) x)
          (w.smooth.differentiable (by decide) x)
      rw [y]
      exact map_add (LinearMap.trace ℝ Plane) _ _
    have e : energy (u.val x) = energy (v.val x) + energy (w.val x) := by
      rcases z x with h|h <;> simp [u,h,energy,total,kinetic]
    rw [integrand,integrand,integrand,g,e]; ring
  have t := test_le_rawFisher d i n m u
  simp only [a,mul_add,integral_add (field_int d.continuous v) (field_int d.continuous w)] at t
  exact t

theorem strict_gain {b K S t Z H : ℝ} {G : Path} {p : Velocity → ℝ}
    (f : Scaled b G) (s : 0 < t) (k : 1 ≤ K) (r : S ≤ K)
    {v w : Field 2} (u : w.val = base p K (b^6))
    (j : ∀ x, S < energy x → v.val x = 0)
    (l : 0 < H) (g : H ≤ ∫ x, G t x * integrand v x)
    (i : rawFisher (G 0) ≤ ENNReal.ofReal Z)
    (y : Z < H + (∫ x, G t x * integrand w x)) :
    rawFisher (G 0) < rawFisher (G t) := by
  have d : ContDiff ℝ 1 (G t) := (f.smooth t s.le).of_le (by simp)
  have m := f.pos.trans_eq (f.mass t).symm
  have c := test_le_rawFisher d (f.int t) (f.nn t) m v
  rcases lt_or_ge Z 0 with z|z
  · rw [ENNReal.ofReal_of_nonpos z.le] at i
    exact i.trans_lt ((ENNReal.ofReal_pos.mpr (l.trans_le g)).trans_le c)
  have a := disjoint_tests d (f.int t) (f.nn t) m v w (fun x => by
    rcases lt_or_ge S (energy x) with h|h
    · exact .inl (j _ h)
    rw [u]
    exact .inr (base_vanish _ k r h))
  exact i.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg z).mpr
    (y.trans_le (add_le_add_left g _)) |>.trans_le a)

end KacLandau.Appendix.Printed
end
