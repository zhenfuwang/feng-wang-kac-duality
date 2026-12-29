import KacLandau.BarrierWeak

/-!
# Control of mass flux through large energy shells

For R = m+1 the diffusion error is bounded by C/R² times the
mass tested on a cutoff at radius 2R. Every estimate here is local
in space, including when the mass of F at positive times is unknown.
-/

noncomputable section
open Set MeasureTheory
namespace KacLandau.Barrier

variable {n : ℕ} {γ ε T t B C : ℝ} {χ : ℝ → ℝ} {F : ℝ → Config n → ℝ}

def localMass (F : ℝ → Config n → ℝ) (m : ℕ) (s : ℝ) := ∫ x, cutoff m x * F s x

private theorem shell_zero {x : Config n} (h : 2 < energy x) :
    laplacian (shellCut 0) x = 0 := by
  have sub : tsupport (shellCut 0 : Config n → ℝ) ⊆ shell n 2 := by
    refine closure_minimal (fun y hy => ?_) (shell_compact n 2).isClosed
    by_contra hh
    apply hy
    apply (shellBump 0).zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    simpa [shellBump] using (not_le.mp (show ¬ energy y ≤ 2 from hh)).le
  have z : x ∉ tsupport (shellCut 0 : Config n → ℝ) := fun hx => h.not_ge (sub hx)
  have e : fderiv ℝ (fderiv ℝ (shellCut 0 : Config n → ℝ)) x = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hx => z (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ hx)))
  simp [laplacian,e]

private theorem larger_cutoff (m : ℕ) (x : Config n) (h : energy (radius m • x) ≤ 2) :
    cutoff (2*m+1) x = 1 := by
  have e : radius (2*m+1) = (1/2:ℝ) * radius m := by
    unfold radius
    push_cast
    field_simp
    ring
  have k (y : Config n) : energy ((1/2:ℝ) • y) = (1/2:ℝ) ^ 2 * energy y := by
    simp [energy,total,kinetic,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]
  apply (shellBump 0).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _),e,mul_smul,k]
  norm_num [shellBump]
  linarith

theorem cutoff_le (γ ε : ℝ) (χ : ℝ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (x : Config n),
      ‖regularized γ ε χ n (cutoff m) x‖ ≤ C * radius m ^ 2 * cutoff (2*m+1) x := by
  obtain ⟨A,k⟩ := (laplacian_compact (shellCut_support (n := n) 0)).exists_bound_of_continuous
    (laplacian_cont (shellCut_smooth 0))
  have a := (norm_nonneg _).trans (k 0)
  refine ⟨‖ε‖ * A,mul_nonneg (norm_nonneg _) a,fun m x => ?_⟩
  rw [regularized_cutoff,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt (energy (radius m • x)) 2 with h|h
  · rw [larger_cutoff m x h,mul_one,mul_assoc,mul_comm A]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (k _) (sq_nonneg _)) (norm_nonneg _)
  rw [shell_zero h,norm_zero,mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (shellCut_nn _ _)

theorem local_integrable (a : ClassicalSolution γ ε χ T F) (ht : t ∈ Icc 0 T) (m : ℕ) :
    Integrable (fun x => cutoff m x * F t x) := by
  have f : Continuous (F t) := a.cont.comp_continuous
    (f := fun x => (t,x)) (by fun_prop) (fun x => ⟨ht,mem_univ _⟩)
  exact ((cutoff_smooth m).continuous.mul f).integrable_of_hasCompactSupport
    (cutoff_compact m).mul_right

theorem flux (a : ClassicalSolution γ ε χ T F) (w : WeakEquation γ ε χ T F)
    (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x)
    (e : ∀ m (x : Config n),
      ‖regularized γ ε χ n (cutoff m) x‖ ≤ C * radius m ^ 2 * cutoff (2*m+1) x)
    (c : 0 ≤ C) (m : ℕ) (b : ∀ s ∈ Icc 0 T, localMass F (2*m+1) s ≤ B)
    (bp : 0 ≤ B) (ht : t ∈ Icc 0 T) :
    ‖localMass F m t - localMass F m 0‖ ≤ C * radius m ^ 2 * B * T := by
  unfold localMass
  rw [w _ (cutoff_smooth m) (cutoff_compact m) t ht]
  have h (s : ℝ) (hs : s ∈ Ioc 0 t) :
      ‖∫ x, regularized γ ε χ n (cutoff m) x * F s x‖ ≤ C * radius m ^ 2 * B := by
    have q : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b s q) (by positivity : 0 ≤ C * radius m ^ 2))
    unfold localMass
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((local_integrable a q _).const_mul _)
    refine ae_of_all _ fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (p s q x),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (e m x) (p s q x)
  refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) h).trans ?_
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- One use of the flux estimate removes at least one power of the radius. -/
theorem remove_power (a : ClassicalSolution γ ε χ T F) (w : WeakEquation γ ε χ T F)
    (p : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x) (i : Integrable (F 0)) (ht : 0 ≤ T)
    (d : ℕ) (b : ∃ K : ℝ, 0 ≤ K ∧ ∀ m s, s ∈ Icc 0 T →
      localMass F m s ≤ K * (m+1:ℝ)^(d+1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m s, s ∈ Icc 0 T → localMass F m s ≤ K * (m+1:ℝ)^d := by
  obtain ⟨K,k,h⟩ := b
  obtain ⟨A,a₀,e⟩ := cutoff_le γ ε χ n
  let U := ∫ x, F 0 x
  have u : 0 ≤ U := integral_nonneg (p _ (left_mem_Icc.mpr ht))
  refine ⟨U + A * K * 2^(d+1) * T,by positivity,fun m s hs => ?_⟩
  have z : localMass F m 0 ≤ U :=
    integral_mono (local_integrable a (left_mem_Icc.mpr ht) m) i
      (fun x => mul_le_of_le_one_left (p _ (left_mem_Icc.mpr ht) x) (shellCut_le _ _))
  have v := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (flux a w p e a₀ m (h (2*m+1)) (by positivity) hs))
  have r : 1 ≤ (m+1:ℝ) := by simp
  have g : radius m * (m+1:ℝ) = 1 := by unfold radius; field_simp
  have y : radius m ≤ 1 := (div_le_one (by positivity : 0 < (m:ℝ)+1)).mpr r
  have q : A * radius m ^ 2 * (K * ((↑(2*m+1 : ℕ):ℝ) + 1)^(d+1)) * T =
      radius m * (A * K * 2^(d+1) * T * (m+1:ℝ)^d) := by
    rw [show (↑(2*m+1 : ℕ):ℝ) + 1 = 2 * (m+1:ℝ) by push_cast; ring,
      mul_pow,pow_succ (m+1:ℝ)]
    linear_combination (A * radius m * K * 2^(d+1) * (m+1:ℝ)^d * T) * g
  rw [q] at v
  rw [add_mul]
  have j := mul_le_of_le_one_left (by positivity :
    0 ≤ A * K * (2:ℝ)^(d+1) * T * (m+1:ℝ)^d) y
  linarith [le_mul_of_one_le_right u (one_le_pow₀ r (n := d))]

end KacLandau.Barrier
end
