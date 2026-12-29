import KacLandau.SDEApproxCompensator

/-!
# Time estimates for weighted moments

The history tests can change with the mesh. The estimates therefore
apply to tests of the earlier positions of the walk itself.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {γ M s ε : ℝ} {φ ψ : Config n → ℝ}
  {w : ℕ → Test (Sample n)}

def Past (s : ℝ) (w : ℕ → Test (Sample n)) : Prop :=
  ∀ m, History ((schedule n).count m s) (w m)

/-- The k-th tick after the end of the history. -/
def moment (P : PDF Velocity) (γ s : ℝ) (w : ℕ → Test (Sample n)) (m k : ℕ)
    (φ : Config n → ℝ) :=
  ∫ r, φ (ticks γ m ((schedule n).count m s + k) r) * w m (driven r) ∂space n P

theorem moment_bound (a : Scheme.Start (P.tensor n) M) (γ s : ℝ)
    (w : ℕ → Test (Sample n)) (m k : ℕ) (i : Integrable φ) :
    |moment P γ s w m k φ| ≤ M * lOne φ := by
  let l := (schedule n).count m s + k
  have j := tick_int a γ m l i
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (tick_bound a γ m l i))
  refine integral_mono ((w m |>.comp driven_meas).mul j).abs j.abs (fun r => ?_)
  change |φ _ * w m (driven r)| ≤ |φ _|
  rw [abs_mul,abs_of_nonneg ((w m).nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((w m).le_one _)

theorem moment_diff (a : Scheme.Start (P.tensor n) M) (γ s : ℝ)
    (w : ℕ → Test (Sample n)) (m k : ℕ) (i : Integrable φ) (j : Integrable ψ) :
    |moment P γ s w m k φ - moment P γ s w m k ψ| ≤ M * lOne (φ-ψ) := by
  let l := (schedule n).count m s + k
  have b := ((w m).comp driven_meas).mul (tick_int a γ m l i)
  have c := ((w m).comp driven_meas).mul (tick_int a γ m l j)
  simp only [Function.comp_apply,Test.comp_apply,l] at b c
  have u := moment_bound a γ s w m k (i.sub j)
  simp only [moment,Pi.sub_apply,sub_mul,integral_sub b c] at u
  exact u

theorem moment_jump (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (d : ContDiff ℝ 2 φ) (b : HasCompactSupport φ) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k, |moment P γ s w m (k+1) φ - moment P γ s w m k φ -
      (schedule n).step m * moment P γ s w m k (generator γ n φ)| ≤
        (schedule n).step m * ε := by
  have u := (scaled_consistency lo hi d b).const_mul M
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds e)] with m hm
  intro k
  let l := (schedule n).count m s + k
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport b
  have y := ((w m).comp driven_meas).mul (tick_int a γ m (l+1) i)
  have z := ((w m).comp driven_meas).mul (tick_int a γ m l i)
  have v := (((w m).comp driven_meas).mul
    (tick_int a γ m l (generator_int lo hi d b))).const_mul ((schedule n).step m)
  simp only [Function.comp_apply,Test.comp_apply] at y z v
  have g := step_error a lo hi d b m l ((h m).mono (Nat.le_add_right _ k))
  simp only [compensatedStep,sub_mul,mul_assoc,integral_sub (y.sub' z) v,integral_sub y z,
    integral_const_mul] at g
  exact g.trans (mul_le_mul_of_nonneg_left hm.le ((schedule n).pos m).le)

theorem moment_lip (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (d : ContDiff ℝ 2 φ) (b : HasCompactSupport φ) :
    ∀ᶠ m in atTop, ∀ k l, |moment P γ s w m k φ - moment P γ s w m l φ| ≤
      |(schedule n).time m k - (schedule n).time m l| *
        (1 + M * lOne (generator γ n φ)) := by
  filter_upwards [moment_jump a lo hi h d b one_pos] with m hm
  intro k l
  apply (schedule n).chain m (F := fun i => moment P γ s w m i φ)
  intro i _
  refine (abs_sub_le _ (moment P γ s w m i φ + (schedule n).step m *
    moment P γ s w m i (generator γ n φ)) _).trans ?_
  rw [← sub_sub,add_sub_cancel_left,abs_mul,abs_of_pos ((schedule n).pos m),mul_add]
  exact add_le_add (hm i) (mul_le_mul_of_nonneg_left
    (moment_bound a γ s w m i (generator_int lo hi d b)) ((schedule n).pos m).le)

theorem moment_modulus (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (i : Integrable φ) (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ k l,
      |moment P γ s w m k φ - moment P γ s w m l φ| ≤
        ε + C * |(schedule n).time m k - (schedule n).time m l| := by
  have p := a.pos
  obtain ⟨g,b,d,u⟩ := lOne_approx i (show 0 < ε/2/M by positivity)
  have j : Integrable g := d.continuous.integrable_of_hasCompactSupport b
  have r := (le_div_iff₀' p).mp u
  refine ⟨_,add_nonneg zero_le_one (mul_nonneg p.le (lOne_nn (generator γ n g))),?_⟩
  filter_upwards [moment_lip a lo hi h (d.of_le (by norm_cast)) b] with m hm
  intro k l
  refine (abs_sub_le _ (moment P γ s w m k g) _).trans ?_
  refine (add_le_add ((moment_diff a γ s w m k i j).trans r)
    (abs_sub_le _ (moment P γ s w m l g) _)).trans ?_
  rw [abs_sub_comm (moment P γ s w m l g)]
  exact (add_le_add le_rfl (add_le_add (hm k l)
    ((moment_diff a γ s w m l i j).trans r))).trans_eq (by ring)

end KacLandau.SDE.Approx
end
