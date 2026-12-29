import KacLandau.BarrierAdjoint

/-! # The weak formulation and the L¹ and L∞ estimates of Appendix A -/

noncomputable section
open Set MeasureTheory Finset
namespace KacLandau.Barrier

variable {n : ℕ} {φ ψ : Config n → ℝ} {γ ε T t B : ℝ} {χ : ℝ → ℝ}
  {F : ℝ → Config n → ℝ}

private theorem pair_integral (γ ε : ℝ) (χ : ℝ → ℝ) (q : ContDiff ℝ 2 ψ)
    (a : ∀ l : Label n, Integrable (fun x => rate γ ε χ l x * φ x * angular l ψ x))
    (b : Integrable (fun x => φ x * laplacian ψ x)) :
    (∫ x, φ x * regularized γ ε χ n ψ x) =
      (∑ l : Label n, ∫ x, rate γ ε χ l x * φ x * angular l ψ x) +
        ε * (∫ x, φ x * laplacian ψ x) := by
  have e (x : Config n) : φ x * regularized γ ε χ n ψ x =
      (∑ l : Label n, rate γ ε χ l x * φ x * angular l ψ x) + ε * (φ x * laplacian ψ x) := by
    rw [regularized_angular _ _ _ q,mul_add,mul_sum,mul_left_comm (φ x) ε]
    congr 1
    exact sum_congr rfl fun l _ => by unfold rate; ring
  simp_rw [e]
  rw [integral_add (integrable_finsetSum _ (fun l _ => a l)) (b.const_mul ε),
    integral_finsetSum _ (fun l _ => a l),integral_const_mul]

/-- Self-adjointness for the regularized Cartesian generator. Only the test
factor is required to have compact support. -/
theorem regularized_symmetry (h : ∀ l : Label n, Continuous (rate γ ε χ l))
    (p : ContDiff ℝ 2 φ) (q : ContDiff ℝ 2 ψ) (k : HasCompactSupport φ) :
    (∫ x, φ x * regularized γ ε χ n ψ x) = ∫ x, regularized γ ε χ n φ x * ψ x := by
  have a (l : Label n) : Integrable (fun x => rate γ ε χ l x * φ x * angular l ψ x) :=
    (((h l).mul p.continuous).mul (angular_cont l q)).integrable_of_hasCompactSupport
      k.mul_left.mul_right
  have b (l : Label n) : Integrable (fun x => rate γ ε χ l x * ψ x * angular l φ x) :=
    (((h l).mul q.continuous).mul (angular_cont l p)).integrable_of_hasCompactSupport
      (angular_compact l p k).mul_left
  have c : Integrable (fun x => φ x * laplacian ψ x) :=
    (p.continuous.mul (laplacian_cont q)).integrable_of_hasCompactSupport k.mul_right
  have d : Integrable (fun x => ψ x * laplacian φ x) :=
    (q.continuous.mul (laplacian_cont p)).integrable_of_hasCompactSupport
      (laplacian_compact k).mul_left
  simp_rw [mul_comm (regularized γ ε χ n φ _)]
  rw [pair_integral γ ε χ q a c,pair_integral γ ε χ p b d,laplacian_symmetry p q k]
  exact congrArg (· + _) (sum_congr rfl fun l _ => rate_symmetry l (h l) p q k)

/-- Strong-to-weak implication. It suffices to know continuity of the
right-hand side on compact cylinders, including at the initial time. -/
theorem ClassicalSolution.weak (a : ClassicalSolution γ ε χ T F)
    (h : ∀ l : Label n, Continuous (rate γ ε χ l))
    (c : ContinuousOn (fun p : ℝ × Config n => regularized γ ε χ n (F p.1) p.2)
      (Icc 0 T ×ˢ univ)) : WeakEquation γ ε χ T F := by
  intro φ p k t ht
  let D (s : ℝ) (x : Config n) := φ x * regularized γ ε χ n (F s) x
  have ct : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ univ) :=
    (p.continuous.comp continuous_snd).continuousOn.mul c
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have i : Integrable (Function.uncurry D)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (tsupport φ))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod k.isCompact)
      (ct.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))).mono_set
        (Set.prod_mono (Ioc_subset_Icc_self.trans sub) (Subset.refl _))
  have z (x : Config n) :
      (∫ s in Ioc 0 t, D s x) = φ x * F t x - φ x * F 0 x := by
    have m : MapsTo (fun s : ℝ => (s,x)) (Icc 0 t) (Icc 0 T ×ˢ univ) :=
      fun _ hs => ⟨sub hs,mem_univ _⟩
    have v : ContinuousOn (fun s => D s x) (Icc 0 t) :=
      ct.comp' (by fun_prop) m
    have w : ContinuousOn (fun s => φ x * F s x) (Icc 0 t) :=
      (a.cont.comp' (by fun_prop) m).const_mul _
    rw [← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 w
      (fun s hs => (a.equation s ⟨hs.1,hs.2.le.trans ht.2⟩ x).const_mul _)
      (v.intervalIntegrable_of_Icc ht.1)
  have b (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun x => φ x * F s x) := by
    have f : Continuous (F s) := a.cont.comp_continuous
      (f := fun x => (s,x)) (by fun_prop) (fun x => ⟨hs,mem_univ _⟩)
    exact (p.continuous.mul f).integrable_of_hasCompactSupport k.mul_right
  rw [← integral_sub (b t ht) (b 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))]
  calc
    _ = ∫ x in tsupport φ, ∫ s in Ioc 0 t, D s x := by
      simp_rw [z]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]).symm
    _ = ∫ s in Ioc 0 t, ∫ x in tsupport φ, D s x := (integral_integral_swap i).symm
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (f := D s) fun x hx => by
        simp [D,image_eq_zero_of_notMem_tsupport hx]).trans
        (regularized_symmetry h p (a.smooth s ⟨hs.1,hs.2.trans ht.2⟩) k)

end KacLandau.Barrier
end
