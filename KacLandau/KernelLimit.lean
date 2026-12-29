import KacLandau.SmoothKernel

/-! # Moving derivatives to the kernel and taking the singular limit -/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
namespace KacLandau

variable {K g : Velocity → ℝ} {γ ε : ℝ} (v : Velocity) (i j k : Axis)

theorem dx_translate_sub (d : Differentiable ℝ g) :
    dx i (fun z => g (v-z)) = fun z => -dx i g (v-z) := by
  funext z
  have h := dir_comp (basis i) z (-(ContinuousLinearMap.id ℝ _))
    (fun y => (hasFDerivAt_id y).const_sub v) d
  simpa [dx,dir] using h

theorem convolve_ibp (a : Mild K) (b : Mild (dx i K)) (d : Differentiable ℝ K)
    (p : Rapid g) (q : Rapid (dx i g)) (s : Differentiable ℝ g) :
    convolve K (dx i g) v = convolve (dx i K) g v := by
  let f := fun z => g (v-z)
  have df : Differentiable ℝ f := by unfold f; fun_prop
  have h : Integrable (fun z => K z * dx i f z) := by
    unfold f
    simp only [dx_translate_sub v i s,mul_neg]
    exact (a.int q v).neg
  have y := dx_ibp i d df (b.int p v) h (a.int p v)
  unfold f at y
  simp only [dx_translate_sub v i s,mul_neg,integral_neg,neg_inj] at y
  exact y

theorem convolve_limit {L : ℝ → Velocity → ℝ} {C : ℝ}
    (m : ∀ ε ∈ Ioc (0:ℝ) 1, Measurable (L ε))
    (b : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ z, |L ε z| ≤ C * rough z)
    (lim : ∀ z, Tendsto (fun ε => L ε z) (𝓝[>] 0) (𝓝 (K z)))
    (p : Rapid g) :
    Tendsto (fun ε => convolve (L ε) g v) (𝓝[>] 0) (𝓝 (convolve K g v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ ((rough_mild.int p.abs v).const_mul C)
    (ae_of_all _ fun z => (lim z).mul_const _)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε h
    exact ((m ε h).mul (p.cont.measurable.comp
      (show Measurable (fun z => v-z) by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε h
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b _ h _) (abs_nonneg _)

theorem convolve_sum {ι : Type*} (s : Finset ι) {L : ι → Velocity → ℝ}
    (k : ∀ i ∈ s, Mild (L i)) (p : Rapid g) :
    (∑ i ∈ s, convolve (L i) g v) = convolve (fun z => ∑ i ∈ s, L i z) g v := by
  simp only [convolve,sum_mul]
  exact (integral_finsetSum _ fun i hi => (k i hi).int p v).symm

theorem limA (l : -3 ≤ γ) (r : γ ≤ 1) (p : Rapid g) :
    Tendsto (fun ε => convolve (regA γ ε i j) g v) (𝓝[>] 0)
      (𝓝 (convolve (fun z => diffusion γ z i j) g v)) :=
  convolve_limit v (fun _ h => (regA_mild i j l r h.1.le h.2).meas)
    (fun _ h z => regA_le _ _ z l r h.1.le h.2) (fun z => regA_lim i j z γ) p

theorem limB (l : -3 ≤ γ) (r : γ ≤ 1) (p : Rapid g) :
    Tendsto (fun ε => convolve (regB γ ε i) g v) (𝓝[>] 0)
      (𝓝 (convolve (fun z => drift γ z i) g v)) :=
  convolve_limit v (fun _ h => (regB_mild i l r h.1.le h.2).meas)
    (fun _ h z => regB_le _ z l r h.1.le h.2) (fun z => regB_lim i z γ) p

theorem limStrength (l : -3 ≤ γ) (r : γ ≤ 1) (p : Rapid g) :
    Tendsto (fun ε => convolve (fun z => pot γ ε z * ‖z‖) g v) (𝓝[>] 0)
      (𝓝 (convolve (strength γ 1) g v)) := by
  refine convolve_limit v (C := 1) ?_ ?_ ?_ p
  · intro ε _
    unfold pot
    fun_prop
  · intro ε h z
    rw [abs_of_nonneg (mul_nonneg (pot_nn _ h.1.le _) (norm_nonneg _)),one_mul]
    simpa using pot_le l r h.1.le h.2 (k := 1) le_rfl (by decide) z
  intro z
  by_cases h : z = 0
  · subst z; simp [strength]
  simpa only [strength,pow_one] using (pot_lim γ z h).mul_const ‖z‖

theorem regA_ibp (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1)
    (p : Rapid g) (q : Rapid (dx k g)) (s : Differentiable ℝ g) :
    convolve (regA γ ε i j) (dx k g) v = convolve (dx k (regA γ ε i j)) g v :=
  convolve_ibp v k (regA_mild _ _ l r e.le a) (dx_regA_mild _ _ _ l r e a)
    (regA_diff _ _ _ e) p q s

theorem regB_ibp (l : -3 ≤ γ) (r : γ ≤ 1) (e : 0 < ε) (a : ε ≤ 1)
    (p : Rapid g) (q : Rapid (dx k g)) (s : Differentiable ℝ g) :
    convolve (regB γ ε i) (dx k g) v = convolve (dx k (regB γ ε i)) g v :=
  convolve_ibp v k (regB_mild _ l r e.le a) (dx_regB_mild _ _ l r e a)
    (regB_diff _ _ e) p q s

/-- The distributional divergence of a is b, including γ = -3. -/
theorem diffusion_div (l : -3 ≤ γ) (r : γ ≤ 1)
    (p : Rapid g) (q : ∀ j, Rapid (dx j g)) (s : Differentiable ℝ g) :
    ∑ j, convolve (fun z => diffusion γ z i j) (dx j g) v =
      convolve (fun z => drift γ z i) g v := by
  refine tendsto_nhds_unique (tendsto_finsetSum univ (fun j _ => limA v i j l r (q j)))
    ((limB v i l r p).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε h
  simp only [regA_ibp v i _ _ l r h.1 h.2 p (q _) s]
  rw [convolve_sum v univ (fun j _ => dx_regA_mild i j j l r h.1 h.2) p]
  simp only [div_regA _ _ _ h.1]

theorem abs_convolve_le {L : Velocity → ℝ} {C : ℝ}
    (k : Mild L) (h : ∀ z, |K z| ≤ C * L z) (p : Rapid g) (nn : ∀ v, 0 ≤ g v) :
    |convolve K g v| ≤ C * convolve L g v := by
  unfold convolve
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    ((k.int p v).const_mul C) (ae_of_all _ fun z => ?_)
  dsimp only
  rw [abs_mul,abs_of_nonneg (nn _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h z) (nn _)

theorem partial_diffusion_le (l : -3 ≤ γ) (r : γ ≤ 1)
    (p : Profile g) (nn : ∀ v, 0 ≤ g v) :
    |convolve (fun z => diffusion γ z i j) (dx k g) v| ≤
      10 * convolve (strength γ 1) g v := by
  refine le_of_tendsto_of_tendsto (limA v i j l r (p.rap_dx k)).abs
    ((limStrength v l r p.rap).const_mul 10) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε h
  rw [regA_ibp _ _ _ _ l r h.1 h.2 p.rap (p.rap_dx k) p.diff]
  have a : Mild (fun z => pot γ ε z * ‖z‖) := by
    refine ⟨by unfold pot; fun_prop,1,zero_le_one,fun z => ?_⟩
    rw [abs_of_nonneg (mul_nonneg (pot_nn _ h.1.le _) (norm_nonneg _)),one_mul]
    simpa using pot_le l r h.1.le h.2 (k := 1) le_rfl (by decide) z
  exact abs_convolve_le _ a (fun z => dx_regA_le i j k z l r h.1) p.rap nn

end KacLandau
end
