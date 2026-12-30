import KacLandau.PrintedBaseline
import KacLandau.PrintedGap
import KacLandau.PrintedTail
import KacLandau.PrintedJump
import KacLandau.PrintedCore

/-! # The angular gain dominates both losses for the actual products -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

open Barrier Hard

theorem balance (A H C L M : ℝ) (h : 0 < H) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), let b := ρ^12; let ε := b^6;
      ρ ∈ Ioc (0:ℝ) 1 ∧ b ∈ Ioc (0:ℝ) (1/2) ∧ ε ≤ ρ ∧ ε^2*A ≤ 1 ∧
      2*ε^2*(C/b) ≤ 1 ∧ M/ρ^8 + L*(C/b)/ρ^8 < H/b^2 := by
  have small {g : ℝ → ℝ} {r : ℝ} (d : Continuous g) (w : g 0 < r) :
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), g ρ < r :=
    d.continuousWithinAt.eventually (gt_mem_nhds w)
  filter_upwards [self_mem_nhdsWithin,small (g := id) continuous_id zero_lt_one,
    small (g := fun x => x^12) (by fun_prop) (show (0:ℝ)^12 < 1/2 by norm_num),
    small (g := fun x => ((x^12)^6)^2 * A) (by fun_prop)
      (r := 1) (by norm_num),
    small (g := fun x => 2*C*x^132) (by fun_prop) (r := 1) (by norm_num),
    small (g := fun x => M*x^16 + L*C*x^4) (by fun_prop) (r := H) (by simpa using h)]
    with ρ r a b e u v
  have z : 0 < ρ := r
  have t : ρ ≤ 1 := le_of_lt a
  refine ⟨⟨z,t⟩,⟨pow_pos z _,b.le⟩,?_,?_,?_,?_⟩
  · rw [← pow_mul]
    simpa using (pow_le_pow_of_le_one z.le t (show 1 ≤ 12 * 6 by decide))
  · exact e.le
  · rw [show 2*((ρ^12)^6)^2*(C/ρ^12) = 2*C*ρ^132 by field_simp]
    exact u.le
  · field_simp
    linarith only [v]

set_option maxHeartbeats 950000 in
theorem scaled_increase {κ : ℝ → ℝ} (d : ContDiff ℝ ∞ κ) (k : HasCompactSupport κ)
    {A c : ℝ} (a : 1 ≤ A) (u : 0 < c) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), let b := ρ^12; let ε := b^6;
      b ∈ Ioc (0:ℝ) 1 ∧ ∀ {p q : Velocity → ℝ}, Packet ρ ε A p q →
      let R := full b ε p q
      c ≤ (∫ x, prod R x * quad κ (innerRamp (b^2)) x) →
      ∃ G, Scaled b G ∧ G 0 = prod R ∧ ∃ t > 0,
        ε^3*t < ε ∧ rawFisher (G 0) < rawFisher (G t) := by
  obtain ⟨D,y,tail⟩ := tail_bounds A a
  have j := add_pos (zero_lt_one.trans_le a) y
  obtain ⟨H,C,S,h,tau,_,jump⟩ := gain d k (pow_pos j 2) u
  let K := max S (2*A+2)
  have r : 2*A+2 ≤ K := le_max_right _ _
  have l : 1 ≤ K := by linarith
  obtain ⟨L,_,loss⟩ := baseline_loss A D K a y r
  obtain ⟨M,_,gap⟩ := initial_gap A D K a y l
  filter_upwards [balance A H C L M h,
    (Core.small_pow tendsto_id 12 (by decide)).eventually jump] with ρ v gainAt
  let b := ρ^12
  let ε := b^6
  obtain ⟨w,e,f,z,ht,margin⟩ := v
  have g : b ∈ Ioc (0:ℝ) 1 := ⟨e.1,e.2.trans (by norm_num)⟩
  have s : ε ∈ Ioc (0:ℝ) 1 := ⟨pow_pos g.1 _,f.trans w.2⟩
  refine ⟨g,?_⟩
  intro p q B R trace
  obtain ⟨i,m,env,costs⟩ := tail e s.1 s.2 f z B
  have sm := full_smooth b ε B.smooth B.corr
  have pos : ∀ x, 0 < R x := full_pos B s.1 g
  have cap (x : Velocity) : R x ≤ A+D :=
    (env x).trans (add_le_add (B.cap _) (mul_le_of_le_one_right y.le (pow_le_one₀ s.1.le s.2)))
  obtain ⟨G,U,V,bound,eqn⟩ := scaled_exists g sm i pos j cap
  have T := div_pos tau g.1
  obtain ⟨t,ts,v,vs,qv⟩ := gainAt G (eqn _ T) (fun t _ => bound t) (by rw [V]; exact trace)
  obtain ⟨W,Wp⟩ := B.field s.1 K
  have ip := gap w s g z B sm pos i m env costs W Wp
  have lp := loss w g T ht B U V pos env W Wp t ⟨ts.1.le,ts.2⟩
  rw [← V] at ip
  refine ⟨G,U,V,t,ts.1,?_,strict_gain U ts.1 l (le_max_left _ _) Wp vs
    (div_pos h (sq_pos_of_pos g.1)) qv ip ?_⟩
  · have le : ε^2*t ≤ ε^2*(C/b) := mul_le_mul_of_nonneg_left ts.2 (sq_nonneg _)
    have lt : ε^2*t < 1 := by change 2*ε^2*(C/b) ≤ 1 at ht; linarith
    rw [show ε^3*t = ε*(ε^2*t) by ring]
    exact mul_lt_of_lt_one_right s.1 lt
  · change M/ρ^8 + L*(C/b)/ρ^8 < H/b^2 at margin
    linarith only [margin,lp]

end KacLandau.Appendix.Printed
end
