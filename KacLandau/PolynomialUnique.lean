import KacLandau.ShellApprox
import KacLandau.WeakTests

/-! # Unique bounded weak master solution for γ = 0 -/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace KacLandau.MaxwellMolecules

variable {n : ℕ} {T : ℝ} {F G : ℝ → PDF (Config n)} {P : PDF (Config n)}
    {f : Config n → ℝ}

theorem approx_cut (c : Continuous f) (d : HasCompactSupport f) {ε : ℝ} (e : 0 < ε) :
    ∃ k : ℕ, ∃ p, Poly p ∧ ∀ x, ‖shellCut k x * p x - f x‖ ≤ ε := by
  obtain ⟨r,hr⟩ := d.bddAbove_image energy_cont.continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt r
  obtain ⟨p,a,b⟩ := approx (shell_compact n (k+2)) c e
  refine ⟨k,p,a,fun x => ?_⟩
  have j : shellCut k x * f x = f x := by
    by_cases h : f x = 0
    · simp [h]
    have v := hr (mem_image_of_mem _ (subset_tsupport f h))
    have w : shellCut k x = 1 := by
      apply (shellBump k).one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
      exact v.trans (hk.le.trans (le_add_of_nonneg_right zero_le_one))
    rw [w,one_mul]
  rw [← j, ← mul_sub,norm_mul,Real.norm_of_nonneg (shellCut_nn _ _)]
  by_cases l : energy x ≤ k+2
  · exact (mul_le_of_le_one_left (norm_nonneg _) (shellCut_le _ _)).trans (b x l).le
  have z : shellCut k x = 0 := by
    apply (shellBump k).zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    exact (not_le.mp l).le
  rw [z,zero_mul]
  exact e.le

theorem int_cut (p : Poly f) (k : ℕ) (Q : PDF (Config n)) :
    Integrable (fun x => shellCut k x * f x) Q.prob :=
  ((shellCut_smooth k).continuous.mul p.cont).integrable_of_hasCompactSupport
    (shellCut_support k).mul_right

variable (h : BoundedWeak (landauMaster 0 n) T P F)
    (g : BoundedWeak (landauMaster 0 n) T P G) (t : ℝ) (ht : t ∈ Icc 0 T)
include h g ht

theorem poly_eq (p : Poly f) (k : ℕ) :
    (∫ x, shellCut k x * f x ∂(F t).prob) = ∫ x, shellCut k x * f x ∂(G t).prob := by
  classical
  induction p with
  | basic u => exact same_mono u k h g t ht
  | add a b s u =>
    simp only [Pi.add_apply,mul_add,integral_add (int_cut a k _) (int_cut b k _),s,u]
  | scale r _ s =>
    simp only [mul_left_comm _ r,integral_const_mul,s]

theorem test_eq (d : Continuous f) (b : HasCompactSupport f) :
    (∫ x, f x ∂(F t).prob) = ∫ x, f x ∂(G t).prob := by
  apply dist_le_zero.mp
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨k,p,a,l⟩ := approx_cut d b (half_pos e)
  have w (Q : PDF (Config n)) :
      dist (∫ x, shellCut k x * p x ∂Q.prob) (∫ x, f x ∂Q.prob) ≤ ε/2 := by
    rw [dist_eq_norm,← integral_sub (int_cut a k Q) (d.integrable_of_hasCompactSupport b)]
    simpa using norm_integral_le_of_norm_le_const (μ := Q.prob)
      (f := fun x => shellCut k x * p x - f x) (ae_of_all _ l)
  refine (dist_triangle _ (∫ x, shellCut k x * p x ∂(F t).prob) _).trans ?_
  rw [dist_comm,poly_eq h g t ht a k]
  have u := w (F t)
  rw [poly_eq h g t ht a k] at u
  linarith [w (G t)]

theorem same : (F t).prob = (G t).prob := by
  obtain ⟨A,a⟩ := h.bounded
  obtain ⟨B,b⟩ := g.bounded
  let C := max 1 (max A B)
  have m : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have v : ∀ᵐ x, F t x ≤ C :=
    (a t ht).mono fun _ h => h.trans ((le_max_left A B).trans (le_max_right _ _))
  have w : ∀ᵐ x, G t x ≤ C :=
    (b t ht).mono fun _ h => h.trans ((le_max_right A B).trans (le_max_right _ _))
  have l : WeakTests (fun _ : ℕ => F t) atTop (G t) := by
    intro φ d c
    simp only [test_eq h g t ht d.continuous c]
    exact tendsto_const_nhds
  let r := (F t).val - (G t).val
  have i : Integrable r := (F t).int.sub (G t).int
  have u : (∫ x, r x ∂(F t).prob) = ∫ x, r x ∂(G t).prob :=
    tendsto_nhds_unique tendsto_const_nhds (l.extend m (Eventually.of_forall fun _ => v) w i)
  obtain ⟨x⟩ := Scheme.Start.exists_of_cap (P := F t) m v
  obtain ⟨y⟩ := Scheme.Start.exists_of_cap (P := G t) m w
  have j := (F t).expect_int.mp (x.expect_int i)
  have k := (G t).expect_int.mp (y.expect_int i)
  rw [PDF.expect,PDF.expect,← sub_eq_zero,← integral_sub j k] at u
  have s := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => by
    rw [← sub_mul]; exact mul_self_nonneg (r z)) (j.sub' k)).mp u
  apply withDensity_congr_ae
  filter_upwards [s] with z hz
  rw [← sub_mul] at hz
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp (mul_self_eq_zero.mp hz))

omit g ht in
theorem unique : UniqueWeak (landauMaster 0 n) T P F :=
  ⟨h,fun _ q s hs => same q h s hs⟩

end KacLandau.MaxwellMolecules
end
