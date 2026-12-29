import KacLandau.Maxwell

/-!
# Exact particle equilibrium

The product Maxwellian is constant along all rotations. We test the
conservative scheme with the constant one function and pass to the angular
generator. The argument allows the full class of bounded C² tests.
-/

noncomputable section
open MeasureTheory Filter Finset Set
namespace KacLandau

theorem Scheme.Valid.zero_mean {X : Type*} [MeasureSpace X] {S : Scheme X}
    {f d : X → ℝ} (h : S.Valid f d) (r : S.Reversible) : ∫ x, d x = 0 := by
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨m,k⟩ := (h.consistent ε e).exists
  have z := k (Test.one X)
  rw [r.one, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (S.pos m)] at z
  simpa only [pair, Test.one, mul_one, zero_add] using
    (le_of_mul_le_mul_left z (S.pos m))

variable {n : ℕ} {φ : Config n → ℝ}

theorem CbTwo.jet (d : CbTwo φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, JetBound φ x C := by
  obtain ⟨A,a⟩ := d.bounded
  obtain ⟨B,b⟩ := d.first
  obtain ⟨D,c⟩ := d.second
  have k (x) := JetBound.of_norm d.smooth ((a x).trans (le_max_left A (max B D)))
    ((b x).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((c x).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨_,(k 0).nn,k⟩

theorem CbTwo.weighted {P : PDF Velocity} (d : CbTwo φ) (p : Profile P.val)
    {γ : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) :
    (collisions γ n).Valid ((P.tensor n).val * φ)
      (landauMaster γ n ((P.tensor n).val * φ)) := by
  have s : ContDiff ℝ 2 ((P.tensor n).val * φ) := (p.tensor_smooth n).mul d.smooth
  rw [← master_eq (φ := (P.tensor n).val * φ) γ s]
  refine (domain_of_orbits (φ := (P.tensor n).val * φ) a b ((P.tensor n).expect_int.mp (d.integrable _)) ?_).valid
  intro l
  obtain ⟨C,h,t⟩ := p.tensor_bound n (order n)
  obtain ⟨D,k,j⟩ := d.jet
  have q (x) : JetBound ((P.tensor n).val * φ) x (4*C*D / scale x ^ order n) := by
    refine ((t x).mul (j x)).le ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div]
  refine ⟨4*C*D,by positivity,fun x => ⟨_,_,chain_twice l _ x s,fun r => ?_⟩⟩
  simpa only [orbit,scale,scale_hit_energy,norm_rel_hit] using
    curvature_bound l _ (hit l r x) (q _).norm₁ (q _).norm₂

namespace Equilibrium

theorem tensor_eq (x : Config n) :
    law.tensor n x = mass⁻¹ ^ n * Real.exp (-(1/2 * (n + energy x))) := by
  change ∏ i, (mass⁻¹ * Real.exp (-(1/2 * size (x i)))) = _
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Real.exp_sum,sum_neg_distrib,← mul_sum]
  simp [size,sum_add_distrib,energy,total]

theorem invariant (l : Label n) (x : Config n) (s) :
    law.tensor n (hit l s x) = law.tensor n x := by
  simp only [tensor_eq,hit,collide_energy]

theorem tensor_master (γ : ℝ) (d : CbTwo φ) :
    landauMaster γ n ((law.tensor n).val * φ) =
    (law.tensor n).val * landauMaster γ n φ := by
  rw [← master_eq (φ := (law.tensor n).val * φ) γ ((profile.tensor_smooth n).mul d.smooth),
    ← master_eq γ d.smooth]
  funext x
  have g (l : Label n) : angular l ((law.tensor n).val * φ) x =
      law.tensor n x * angular l φ x := by
    have a : orbit l ((law.tensor n).val * φ) x =
        fun s => law.tensor n x * orbit l φ x s := by
      funext s
      simp only [orbit,Pi.mul_apply,invariant]
    have b : deriv (orbit l ((law.tensor n).val * φ) x) =
        fun s => law.tensor n x * deriv (orbit l φ x) s := by
      funext s
      rw [a,deriv_const_mul_field]
    rw [angular,angular,b,deriv_const_mul_field]
  simp only [master,Pi.mul_apply,g,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The stationary product is a bounded weak solution for every particle count. -/
theorem particle {γ : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) (T : ℝ) (n : ℕ) :
    CbWeak γ T (law.tensor n) (fun _ => law.tensor n) := by
  refine ⟨rfl, ⟨cap^n, ae_of_all _ (fun _ => pdf_tensor_cap (ae_of_all _ bounded) n)⟩,
    fun φ d => ⟨continuousOn_const, fun t _ => ?_⟩⟩
  have h := d.weighted profile a b
  rw [tensor_master γ d] at h
  refine ⟨(law.tensor n).expect_int.mpr h.int',?_⟩
  rw [(law.tensor n).expect (landauMaster γ n φ), show (∫ x, law.tensor n x * landauMaster γ n φ x) = 0 from
    h.zero_mean (collision_reversible γ n)]
  exact hasDerivAt_const _ _

end Equilibrium
end KacLandau
end
