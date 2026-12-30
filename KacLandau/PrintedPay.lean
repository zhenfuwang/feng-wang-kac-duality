import KacLandau.PrintedControl

/-! # The baseline variational field and its six scalar payoffs -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open MaxwellMolecules JointFisher
variable {ρ ε A K R : ℝ} {p q : Velocity → ℝ}

def part (p : Velocity → ℝ) (K ε : ℝ) (i : Index 2) := coord i ∘ base p K ε

def pay (p : Velocity → ℝ) (K ε : ℝ) (i : Index 2) (x : Plane) :=
  2 * dir (unit i) (part p K ε i) x - part p K ε i x ^ 2

theorem Packet.part_smooth (h : Packet ρ ε A p q) (s : 0 < ε) (K : ℝ) (i : Index 2) :
    ContDiff ℝ ∞ (part p K ε i) :=
  (((h.score_smooth s i.2).comp (contDiff_apply ℝ _ i.1)).mul
    ((mask_smooth K ε).comp (contDiff_apply ℝ _ (other i.1)))).neg

theorem Packet.pay_smooth (h : Packet ρ ε A p q) (s : 0 < ε) (K : ℝ) (i : Index 2) :
    ContDiff ℝ ∞ (pay p K ε i) :=
  (contDiff_const.mul (dir_inf (h.part_smooth s K i) _)).sub ((h.part_smooth s K i).pow 2)

def outsideBase (A K ε : ℝ) (i : Fin 2) (x : Plane) :=
  A < ‖x i‖ ∨ ‖x (other i)‖ < K ∨ 3 < ε^2*‖x (other i)‖

theorem Packet.part_zero (h : Packet ρ ε A p q) (i : Index 2)
    (x : Plane) (l : outsideBase A K ε i.1 x) : part p K ε i x = 0 := by
  change -(score p ε i.2 (x i.1) * mask K ε (x (other i.1))) = 0
  rcases l with t|t|t
  · rw [h.score_away _ t,zero_mul,neg_zero]
  · rw [mask_inner t.le,mul_zero,neg_zero]
  rw [mask_outer t.le,mul_zero,neg_zero]

theorem Packet.pay_zero (h : Packet ρ ε A p q) (i : Index 2)
    (x : Plane) (l : outsideBase A K ε i.1 x) : pay p K ε i x = 0 := by
  have a : IsOpen {y | outsideBase A K ε i.1 y} :=
    (isOpen_lt continuous_const (continuous_apply _).norm).union
      ((isOpen_lt (continuous_apply _).norm continuous_const).union
        (isOpen_lt continuous_const (continuous_const.mul (continuous_apply _).norm)))
  have e : part p K ε i =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_mem_set.mpr (a.mem_nhds l)).mono (fun y hy => h.part_zero i y hy)
  simp [pay,dir,e.fderiv_eq,h.part_zero i x l]

theorem Packet.part_compact (h : Packet ρ ε A p q) (s : 0 < ε) (K : ℝ) (i : Index 2) :
    HasCompactSupport (part p K ε i) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (max A (3/ε^2)))
  intro x hx
  apply h.part_zero
  by_contra y
  unfold outsideBase at y
  push Not at y
  apply hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg
    ((show 0 ≤ 3/ε^2 by positivity).trans (le_max_right _ _))]
  intro j
  have t : j = i.1 ∨ j = other i.1 := by
    generalize i.1 = u
    fin_cases j <;> fin_cases u <;> decide
  rcases t with e|e
  · rw [e]; exact y.1.trans (le_max_left _ _)
  rw [e]
  exact ((le_div_iff₀ (sq_pos_of_pos s)).mpr (by rw [mul_comm]; exact y.2.2)).trans
    (le_max_right _ _)

theorem Packet.pay_compact (h : Packet ρ ε A p q) (s : 0 < ε) (K : ℝ) (i : Index 2) :
    HasCompactSupport (pay p K ε i) := by
  have c := h.part_compact s K i
  exact ((c.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => 2 * L (unit i))
    (by simp)).sub (c.comp_left (g := fun a => a^2) (by norm_num))

theorem Packet.field (h : Packet ρ ε A p q) (s : 0 < ε) (K : ℝ) :
    ∃ w : Field 2, w.val = base p K ε := by
  have e : base p K ε = fun x => ∑ i, part p K ε i x • unit i :=
    funext fun x => (expansion _).symm
  rw [e]
  let g (i : Index 2) (x : Plane) := part p K ε i x • unit i
  have d (i : Index 2) : ContDiff ℝ 1 (g i) :=
    ((h.part_smooth s K i).smul (contDiff_const (c := unit i))).of_le (by simp)
  refine ⟨⟨fun x => ∑ i, g i x,ContDiff.sum (f := g) (fun i _ => d i),?_⟩,rfl⟩
  apply HasCompactSupport.intro (isCompact_iUnion (fun i => h.part_compact s K i))
  intro x hx
  apply Finset.sum_eq_zero
  intro i _
  have u : x ∉ tsupport (part p K ε i) := fun l => hx (mem_iUnion.mpr ⟨i,l⟩)
  unfold g
  rw [image_eq_zero_of_notMem_tsupport u,zero_smul]

theorem base_integrand {w : Field 2} (v : w.val = base p K ε) (x : Plane) :
    integrand w x = ∑ i, pay p K ε i x := by
  rw [integrand,div_sum,energy_sum,v,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

theorem base_vanish (p : Velocity → ℝ) (k : 1 ≤ K) (r : R ≤ K) {x : Plane}
    (l : energy x ≤ R) : base p K ε x = 0 := by
  have a (i : Fin 2) : ‖x i‖ ≤ K := by
    have w : ‖x i‖^2 ≤ energy x :=
      Finset.single_le_sum (f := fun j => kinetic (x j)) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith
  ext i j
  change -(score p ε j _ * mask K ε _) = 0
  rw [mask_inner (a _),mul_zero,neg_zero]

theorem pay_control (A K : ℝ) (a : 1 ≤ A) :
    ∃ C > 0, ∀ {ρ ε : ℝ} {p q : Velocity → ℝ}, ρ ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
      Packet ρ ε A p q → ∀ i, Ctrl unit (C / ρ^8) 2 (pay p K ε i) := by
  obtain ⟨B,b,u⟩ := mask_ctrl K
  let H := 2^3 * quotientCap A 3 * B
  have y := quotientCap_pos (zero_lt_one.trans_le a) 3
  have j : 0 < H := by unfold H; positivity
  refine ⟨2*H+4*H*H,by positivity,?_⟩
  intro ρ ε p q r s h i
  have z := r.1
  have d := h.score_smooth s.1 i.2
  have v := mask_smooth K ε
  have w := d.comp (contDiff_apply ℝ _ i.1)
  have l := v.comp (contDiff_apply ℝ _ (other i.1))
  have m := Ctrl.mul w l (show 0 ≤ quotientCap A 3 / ρ^4 by positivity) b.le
    ((Ctrl.of_flat (h.score_jet a r s.1 i.2)).slot d i.1) ((u ε s).slot v (other i.1))
  have t : Ctrl unit (H / ρ^4) 3 (part p K ε i) := by
    rw [show H / ρ^4 = 2^3 * (quotientCap A 3 / ρ^4) * B by unfold H; ring]
    simpa only [neg_one_mul] using! m.scale (w.mul l) (c := -1) (by norm_num)
  have D := h.part_smooth s.1 K i
  have F := dir_inf D (unit i)
  have W : Ctrl unit (H / ρ^4) 2 (dir (unit i) (part p K ε i)) := t.2 i
  have E := W.add W F F
  have J := (Ctrl.mul (n := 2) (D := unit (n := 2)) D D (by positivity : 0 ≤ H / ρ^4)
    (by positivity : 0 ≤ H / ρ^4) t.1 t.1).scale (D.mul D) (c := -1) (by norm_num)
  have M := E.add J (F.add F) (contDiff_const.mul (D.mul D))
  simp only [neg_one_mul,← two_mul,← sq,← sub_eq_add_neg] at M
  refine M.mono ?_
  have Z : ρ^4 ≤ 1 := pow_le_one₀ z.le r.2
  field_simp
  nlinarith [mul_le_of_le_one_right j.le Z]

end KacLandau.Appendix.Printed
end
