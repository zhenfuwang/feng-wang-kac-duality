import KacLandau.AppendixNextLocalH

/-! # Removing the collision cutoffs and the entropy offset -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

open Barrier.Entropy
variable {M γ T δ a : ℝ} {u : ℝ → Config n → ℝ} {W : Label n → Config n → ℝ}
variable {k : ℕ}

variable {C K s : ℝ} {U : ℝ → Config n → ℝ}


variable {χs : ℕ → Config n → ℝ} {d : ℕ → ℝ} {L : ℝ}

theorem force_dct (h : Positive γ M T u) (q : Step γ k U) (hs : s ∈ Icc 0 T)
    (c : ∀ m, Continuous (χs m)) (t : ∀ m, HasCompactSupport (χs m))
    (e : ∀ m x, |χs m x| ≤ 1) (r : ∀ᵐ x, Tendsto (fun j => χs j x) atTop (𝓝 (χ x)))
    (p : ∀ j, d j ∈ Icc 0 L) (w : Tendsto d atTop (𝓝 δ)) :
    Tendsto (fun j => ∫ y in Ioc 0 s, force (χs j) (add (d j) (u y)) (U y)) atTop
      (𝓝 (∫ y in Ioc 0 s, force χ (add δ (u y)) (U y))) := by
  obtain ⟨B,b,z⟩ := step_bound q
  have sub : Ioc 0 s ⊆ Icc 0 T := fun _ hy => ⟨hy.1.le,hy.2.trans hs.2⟩
  have mem := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun y hy => sub hy
  have Y (y : ℝ) : Integrable (U y) := by
    obtain ⟨v,a⟩ := selected q y
    rw [a]
    exact v.int γ Appendix.cut
  have pm := h.pos
  have pl := (p 0).1.trans (p 0).2
  have R (j y) (hy : y ∈ Icc 0 T) :
      ∀ᵐ x, ‖χs j x ^ 2 * add (d j) (u y) x * U y x‖ ≤ (M+L)*|U y x| := by
    filter_upwards [h.cap y hy] with x hx
    rw [norm_mul,norm_mul,norm_pow,norm_eq_abs,norm_eq_abs,norm_eq_abs]
    have a : |add (d j) (u y) x| ≤ M + L := by
      rw [add,abs_of_nonneg (add_nonneg (h.posVal y x) (p j).1)]
      exact add_le_add ((le_abs_self _).trans hx) (p j).2
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (e j x))).trans a) (abs_nonneg _)
  refine tendsto_integral_of_dominated_convergence (fun _ => (M+L)*B)
    (fun j => ((force_time h (c j) (t j) q (d j)).mono_set sub).1)
    (integrable_const _) (fun j => mem.mono fun y hy => ?_) (mem.mono fun y hy => ?_)
  · unfold force
    refine (norm_integral_le_of_norm_le ((Y y).abs.const_mul (M+L)) (R j y hy)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (z y).1 (by positivity)
  unfold force
  exact tendsto_integral_of_dominated_convergence _
    (fun j => (((c j).pow 2).aestronglyMeasurable.mul
      ((h.int y).1.add aestronglyMeasurable_const)).mul (Y y).1)
    ((Y y).abs.const_mul (M+L)) (fun j => R j y hy)
    (r.mono fun x hx => ((hx.pow 2).mul (w.const_add (u y x))).mul_const _)

theorem H_compact {φ : Config n → ℝ}
    (h : Positive γ M T u) (hs : s ∈ Icc 0 T)
    (v : Continuous φ) (k : HasCompactSupport φ)
    (c : ∀ m, Continuous (χs m)) (t : ∀ m, HasCompactSupport (χs m))
    (e : ∀ m x, |χs m x| ≤ φ x) (r : ∀ᵐ x, Tendsto (fun j => χs j x) atTop (𝓝 (χ x)))
    (p : ∀ j, d j ∈ Icc 0 L) (w : Tendsto d atTop (𝓝 δ)) :
    Tendsto (fun j => ∫ x, H (χs j) (add (d j) (u s)) x) atTop
      (𝓝 (∫ x, H χ (add δ (u s)) x)) := by
  obtain ⟨A,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M+L)).bddAbove_image
    Real.continuous_mul_log.norm.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun x => φ x^2*A)
    (fun j => (H_true h (c j) (t j) hs (p j).1 (p j).2).1)
    (((v.pow 2).integrable_of_hasCompactSupport (sq_compact k)).mul_const _)
    (fun j => (h.cap s hs).mono fun x hx => ?_) (r.mono fun x hx => ?_)
  · rw [H,norm_mul,norm_pow,norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (e j x) 2)
      (b (mem_image_of_mem _ (show add (d j) (u s) x ∈ Icc 0 (M+L)
        from ⟨add_nonneg (h.posVal s x) (p j).1,
          add_le_add ((le_abs_self _).trans hx) (p j).2⟩))) (norm_nonneg _) (sq_nonneg _)
  exact (hx.pow 2).mul (Real.continuous_mul_log.continuousAt.tendsto.comp (w.const_add (u s x)))

theorem shell_abs (j : ℕ) (x : Config n) : |shellCut j x| ≤ 1 := by
  rw [abs_of_nonneg (shellCut_nn _ _)]
  exact shellCut_le _ _

theorem avg_abs (l m : ℕ) (x : Config n) : |avg l m x| ≤ shellCut l x := by
  have b (j : ℕ) : layer l (width (j+m)) x ≤ shellCut l x :=
    mul_le_of_le_one_right (shellCut_nn _ _) (holes_range Finset.univ _).2
  unfold avg
  have p := Finset.sum_nonneg (s := Finset.range m) (fun j _ => (layer_range l (width (j+m)) x).1)
  rw [abs_of_nonneg (mul_nonneg (by positivity) p)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range m)
    (fun j _ => b j)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (shellCut_nn _ _) inv_mul_le_one

theorem shellH (h : Positive γ M T u) (lo : -3 ≤ γ) (hi : γ ≤ 1) (j : ℕ)
    (v : Constants M δ a C K) (q : Step γ k U) (hs : s ∈ Icc 0 T) :
    ((∫ x, H (shellCut j) (add δ (u s)) x) - ∫ x, H (shellCut j) (add δ (u 0)) x) +
      a * (∫ y in Ioc 0 s, force (shellCut j) (add δ (u y)) (U y)) ≤ 0 := by
  have c (m) := (avg_diff (n := n) m j).continuous
  have t (m) := avg_compact (n := n) m j
  have l' (_m : ℕ) : δ ∈ Icc 0 δ := ⟨v.d.le,le_rfl⟩
  have e {r : ℝ} (hr : r ∈ Icc 0 T) := H_compact h hr
    (shellCut_smooth j).continuous (shellCut_support j) c t (avg_abs j)
    (avg_lim n j) l' tendsto_const_nhds
  have y := force_dct h q hs c t (fun m => avg_range m j) (avg_lim n j) l' tendsto_const_nhds
  have a' := ((tendsto_finsetSum (Finset.univ (α := Label n)) (fun l _ =>
    avg_cost l lo hi j)).const_mul C).const_mul s
  rw [Finset.sum_const_zero,mul_zero,mul_zero] at a'
  exact le_of_tendsto_of_tendsto (((e hs).sub (e ⟨le_rfl,hs.1.trans hs.2⟩)).add (y.const_mul a))
    a' (Eventually.of_forall fun m => localH h v (avg_diff m j) (t m)
      (avg_range m j) (avg_away m n j) q hs)


theorem shell_cost (h : Positive γ M T u) (lo : -3 ≤ γ) (hi : γ ≤ 1) (j : ℕ)
    (q : Step γ k U) (hs : s ∈ Icc 0 T) :
    ((∫ x, H (shellCut j) (u s) x) - ∫ x, H (shellCut j) (u 0) x) +
      (∫ y in Ioc 0 s, force (shellCut j) (u y) (U y)) ≤ 0 := by
  have e (m : ℕ) : radius m ∈ Icc 0 1 :=
    ⟨(radius_pos m).le,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ m + 1 by simp) |>.trans (by norm_num)⟩
  have c (_ : ℕ) := (shellCut_smooth (n := n) j).continuous
  have t (_ : ℕ) := shellCut_support (n := n) j
  have r : ∀ᵐ x : Config n, Tendsto (fun _ : ℕ => shellCut j x) atTop (𝓝 (shellCut j x)) :=
    ae_of_all _ fun _ => tendsto_const_nhds
  have d {y : ℝ} (hy : y ∈ Icc 0 T) := H_compact h hy (c 0) (t 0) c t
    (fun _ x => (abs_of_nonneg (shellCut_nn j x)).le) r e radius_lim
  have y := force_dct h q hs c t (fun _ => shell_abs j) r e radius_lim
  have b := ((d hs).sub (d ⟨le_rfl,hs.1.trans hs.2⟩)).add ((radius_lim.const_sub 1).mul y)
  have a : add 0 = (id : (Config n → ℝ) → Config n → ℝ) := by ext; simp [add]
  simp only [sub_zero,one_mul,a,id_eq] at b
  refine le_of_tendsto b (Eventually.of_forall fun m => ?_)
  obtain ⟨C,K,v⟩ := constants M (radius_pos m) (sub_nonneg.mpr (e m).2)
    (sub_lt_self 1 (radius_pos m))
  exact shellH h lo hi j v q hs

theorem shell_limit (x : Config n) : Tendsto (fun j => shellCut j x) atTop (𝓝 1) := by
  obtain ⟨m,b⟩ := exists_nat_gt (energy x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with j hj
  symm
  apply (shellBump j).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
  change energy x ≤ j + 1
  linarith [show (m:ℝ) ≤ j by exact_mod_cast hj]

theorem shell_entropy {P : PDF (Config n)} (i : Integrable energy P.prob)
    (b : ∀ᵐ x, |P x| ≤ M) :
    Tendsto (fun j => ∫ x, H (shellCut j) P.val x) atTop (𝓝 P.entropy) := by
  have f := P.expect_int.mp (P.log_int (le_max_left 1 M) (b.mono fun _ hx =>
    (le_abs_self _).trans (hx.trans (le_max_right _ _))) energy_nn i (energy_gaussian n))
  refine tendsto_integral_of_dominated_convergence _
    (fun j => ((shellCut_smooth j).continuous.pow 2).aestronglyMeasurable.mul f.1) f.abs
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [H,norm_mul,norm_pow,norm_eq_abs,norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (shell_abs _ _))
  simpa only [H,one_pow,one_mul] using ((shell_limit x).pow 2).mul_const (P x * log (P x))

theorem initial_cost {P : PDF (Config n)} {G : ℝ → PDF (Config n)}
    (g : IntegratedWeak (landauMaster γ n) T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T) (ip : Integrable energy P.prob)
    (q : Step γ k U) (hs : s ∈ Icc 0 T) :
    (G s).entropy + action G s U ≤ P.entropy := by
  obtain ⟨M,h⟩ := positive g lo hi p
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,p.le⟩
  have l {t : ℝ} (ht : t ∈ Icc 0 T) :=
    shell_entropy (g.momentum_energy ht ip).2.1 (h.cap t ht)
  have y := force_dct (χ := fun _ => 1) h q hs (fun j => (shellCut_smooth j).continuous)
    shellCut_support shell_abs (ae_of_all _ shell_limit)
    (d := fun _ => 0) (fun _ => show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    tendsto_const_nhds
  have r : (G s).entropy - (G 0).entropy +
      (∫ y in Ioc 0 s, force (fun _ => 1) (add 0 (G y).val) (U y)) ≤ 0 := by
    refine le_of_tendsto (((l hs).sub (l z)).add y) (Eventually.of_forall fun j => ?_)
    simpa only [force,add,add_zero] using shell_cost h lo hi j q hs
  have d : (∫ y in Ioc 0 s, force (fun _ => 1) (add 0 (G y).val) (U y)) = action G s U := by
    simp [action,value,PDF.expect,force,add]
  rw [d,PDF.same_entropy g.initial] at r
  linarith

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
