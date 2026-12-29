import KacLandau.Elliptic

/-! # Matching the coefficient powers to the two hypotheses on the initial datum -/

noncomputable section
namespace KacLandau

/-- Order of the weight in the lower order term relative to the Fisher weight. -/
def driftOrder (γ : ℝ) := max 0 (γ+2)

/-- Order of the weight on the Fisher information. -/
def theta (γ : ℝ) := 2 * driftOrder γ - γ

theorem driftOrder_nn (γ : ℝ) : 0 ≤ driftOrder γ := le_max_left _ _
theorem driftOrder_ge (γ : ℝ) : γ + 2 ≤ driftOrder γ := le_max_right _ _
theorem driftOrder_upper {γ : ℝ} (r : γ ≤ 1) : driftOrder γ ≤ 3 :=
  max_le (by norm_num) (by linarith)
theorem driftOrder_ge_zero (γ : ℝ) : max γ 0 ≤ driftOrder γ :=
  max_le (by linarith [driftOrder_ge γ]) (driftOrder_nn γ)

theorem theta_eq (γ : ℝ) : theta γ = max (-γ) (γ+4) := by
  unfold theta driftOrder
  rcases le_total (γ+2) 0 with a|a
  · rw [max_eq_left a,max_eq_left (by linarith)]; ring
  rw [max_eq_right a,max_eq_right (by linarith)]
  ring

theorem theta_nn (γ : ℝ) : 0 ≤ theta γ := by
  linarith [driftOrder_nn γ,driftOrder_ge γ,show theta γ = 2 * driftOrder γ - γ from rfl]

theorem theta_plus (γ : ℝ) : theta γ + γ = 2 * driftOrder γ := by unfold theta; ring

theorem theta_fisher (γ : ℝ) : theta γ ≤ fisherOrder γ := by
  unfold fisherOrder
  rw [theta_eq]
  apply max_le (le_max_left _ _)
  rcases le_total γ (-2) with h|h
  · exact (show γ+4 ≤ -γ by linarith).trans (le_max_left _ _)
  exact (show γ+4 ≤ 2*γ+6 by linarith).trans (le_max_right _ _)

theorem theta_moment {γ : ℝ} (l : -3 ≤ γ) : 2 * theta γ ≤ momentOrder γ := by
  rw [theta_eq,momentOrder]
  rcases le_total γ (-2) with h|h
  · rw [max_eq_left (by linarith : γ + 4 ≤ -γ)]
    exact le_trans (by linarith) (le_max_left 6 _)
  rw [max_eq_right (by linarith : -γ ≤ γ + 4)]
  exact le_trans (by linarith) (le_max_right 6 (2*γ+8))

theorem theta_upper {γ : ℝ} (l : -3 ≤ γ) (r : γ ≤ 1) : theta γ ≤ 5 :=
  by linarith [theta_moment l,momentOrder_le r]

theorem theta_diff {γ : ℝ} (l : -3 ≤ γ) : theta γ - γ ≤ 6 := by
  rw [theta_eq,← max_sub_sub_right]
  exact max_le (by linarith) (by linarith)

theorem driftOrder_moment {γ : ℝ} (r : γ ≤ 1) : driftOrder γ ≤ momentOrder γ :=
  le_trans (driftOrder_upper r) ((show (3:ℝ) ≤ 6 by norm_num).trans (momentOrder_ge _))

theorem fisher_lower (γ : ℝ) : γ + 4 ≤ fisherOrder γ := by
  have h := theta_fisher γ
  rw [theta_eq] at h
  exact (le_max_right _ _).trans h

theorem fisher_upper {γ : ℝ} (l : -3 ≤ γ) : fisherOrder γ ≤ momentOrder γ := by
  unfold fisherOrder momentOrder
  exact max_le ((show -γ ≤ 6 by linarith).trans (le_max_left _ _))
    ((show 2*γ+6 ≤ 2*γ+8 by linarith).trans (le_max_right _ _))

theorem br_mul (p q : ℝ) (v : Velocity) : br p v * br q v = br (p+q) v :=
  (br_add p q v).symm

theorem br_div (p q : ℝ) (v : Velocity) : br p v / br q v = br (p-q) v :=
  (br_sub p q v).symm

end KacLandau
end
