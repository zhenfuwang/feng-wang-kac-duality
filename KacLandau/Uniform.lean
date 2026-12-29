import KacLandau.Production

/-! # Dissipation estimate independent of both approximation parameters -/

noncomputable section
open MeasureTheory
namespace KacLandau

private theorem absorption {B c N : ℝ} (c₀ : 0 < c) (B₀ : 0 < B) (n : 0 < N) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ F J L T m : ℝ,
      m ≤ N → T ≤ 12001 * (J+L) →
      (∀ δ : ℝ, 0 < δ → L ≤ δ * (J+L) + 1152/δ*m) →
      (∀ η : ℝ, 0 < η → F + 2*c*J ≤ 3*η*T + errorCost B η * (L+m)) →
      F + D*T ≤ C := by
  let η := c/(3*12001)
  have h : 0 < η := by unfold η; positivity
  let V := errorCost B η
  have v : 0 < V := errorCost_pos B₀ h
  let R := 2*c+V
  have r : 0 < R := by unfold R; positivity
  let δ := c/(2*R)
  have d : 0 < δ := by unfold δ; positivity
  refine ⟨c/(2*12001),by positivity,(V + R*(1152/δ))*N,by positivity,?_⟩
  intro F J L T m mN t ell y
  have u : 3*η*T ≤ c*(J+L) := by
    unfold η
    linarith only [mul_le_mul_of_nonneg_left t c₀.le]
  have z : F + c*(J+L) ≤ R*L + V*m := by
    unfold R V
    linarith only [u,y η h]
  have k : R*δ = c/2 := by unfold δ; field_simp
  have l : R * L ≤ c/2*(J+L) + R*(1152/δ)*m := by
    refine (mul_le_mul_of_nonneg_left (ell δ d) r.le).trans_eq ?_
    rw [mul_add,← mul_assoc,k]
    ring
  have q : F + c/2*(J+L) ≤ (V + R*(1152/δ))*m := by linarith only [z,l]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mN (by positivity : 0 ≤ V + R*(1152/δ)))
  linarith only [q,mul_le_mul_of_nonneg_left t c₀.le]

theorem uniform_fisher {M N : ℝ} (γ : ℝ) (m : 1 ≤ M) (n : 1 ≤ N) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (w : Window γ) (b : Offset) (P : PDF Velocity) (u : Velocity → ℝ),
        Slice γ M N P → Third P.val → NormalEnergy P → ShortTest u →
        (∀ v, u v = landau γ P.val v) →
        (∫ v, w.W v * b.de P u v) + D * (∫ v, w.total b P v) ≤ C := by
  have h : 0 < budget M N := by
    unfold budget
    linarith only [powerConst_ge m n,chargeBudget_ge m n]
  obtain ⟨D,d,C,c,k⟩ := absorption (coercivity_pos γ m) h (zero_lt_one.trans_le n)
  refine ⟨D,d,C,c,fun w b P u s a e t eq =>
    k _ _ _ _ _ s.bound (w.total_le b a.toProfile) (fun _ r => w.L_le b a.toProfile r s.int)
      (fun _ r => w.production b s a e r t eq)⟩

end KacLandau
end
