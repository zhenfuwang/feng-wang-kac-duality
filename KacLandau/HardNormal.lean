import KacLandau.HardScaleGaussian

/-!
# Energy and centering for perturbed hard-cutoff data

A small second component, dilated far enough in cutoff units, supplies the
missing energy. Its weight can be chosen arbitrarily small after ε is fixed.
The subsequent Maxwellian perturbation preserves both normalizations.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.HardScale

variable {P Q : PDF Velocity} {δ ε : ℝ}

private theorem kinetic_pos (i : Integrable kinetic P.prob) :
    0 < ∫ v, kinetic v ∂P.prob := by
  have h : ∀ᵐ v ∂P.prob, v ≠ 0 := by
    rw [ae_iff]
    exact P.ac (by simp)
  refine (integral_nonneg kinetic_nn).lt_of_ne ?_
  intro z
  have j := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ kinetic_nn) i).mp z.symm
  obtain ⟨v,y,t⟩ := (j.and h).exists
  exact (pow_pos (norm_pos_iff.mpr t) 2).ne' y

private theorem kinetic_mix (d : δ ∈ Icc (0:ℝ) 1)
    (i : Integrable kinetic P.prob) (j : Integrable kinetic Q.prob) :
    Integrable kinetic (mix d P Q).prob ∧
    (∫ v, kinetic v ∂(mix d P Q).prob) =
      (1 - δ) * (∫ v, kinetic v ∂P.prob) + δ * (∫ v, kinetic v ∂Q.prob) := by
  rw [PDF.expect_int,PDF.expect,PDF.expect,PDF.expect]
  simp only [mix_apply,add_mul,mul_assoc]
  have a := (P.expect_int.mp i).const_mul (1-δ)
  have b := (Q.expect_int.mp j).const_mul δ
  exact ⟨a.add b,by rw [integral_add a b,integral_const_mul,integral_const_mul]⟩

private theorem kinetic_dilate (p : 0 < ε) (i : Integrable kinetic P.prob) :
    Integrable kinetic (dilate p P).prob ∧
    (∫ v, kinetic v ∂(dilate p P).prob) = ε^2 * ∫ v, kinetic v ∂P.prob := by
  have e (v : Velocity) : kinetic (ε • v) = ε^2 * kinetic v := by
    simp [kinetic,norm_smul,mul_pow]
  constructor
  · rw [dilate_prob,integrable_map_measure kinetic_cont.aestronglyMeasurable
      (show Measurable (fun v : Velocity => ε • v) by fun_prop).aemeasurable]
    simpa only [Function.comp_def,e] using i.const_mul (ε^2)
  rw [dilate_expect]
  simp_rw [e, integral_const_mul]

/-- The correction scale can be chosen for every positive mixture weight,
uniformly for all sufficiently small positive cutoff radii. -/
theorem correct_energy (h : ContDiff ℝ ∞ P.val) (k : HasCompactSupport P.val) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : 0 < ε, ∀ {δ : ℝ} (d : δ ∈ Icc (0:ℝ) 1), 0 < δ →
      ∃ (L : ℝ) (u : 0 < L), 1 ≤ L ∧ NormalEnergy (dilate p (mix d P (dilate u P))) := by
  have i : Integrable kinetic P.prob :=
    P.expect_int.mpr ((h.continuous.mul kinetic_cont).integrable_of_hasCompactSupport k.mul_right)
  let K := ∫ v, kinetic v ∂P.prob
  have a : 0 < K := kinetic_pos i
  have l : Tendsto (fun ε : ℝ => ε^2 * K) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have t : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (t.pow 2).mul_const K
  filter_upwards [l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3))] with ε b
  intro p δ d r
  let y := (3 / ε^2 - (1-δ)*K) / (δ*K)
  have t : K ≤ 3 / ε^2 := (le_div_iff₀ (pow_pos p 2)).mpr (by rw [mul_comm]; exact b.le)
  have z : 1 ≤ y := by
    apply (le_div_iff₀ (mul_pos r a)).mpr
    linarith
  have u := Real.one_le_sqrt.mpr z
  have v := zero_lt_one.trans_le u
  obtain ⟨j,w⟩ := kinetic_dilate v i
  obtain ⟨g,f⟩ := kinetic_mix d i j
  obtain ⟨m,e⟩ := kinetic_dilate p g
  refine ⟨Real.sqrt y,v,u,m,?_⟩
  rw [e,f,w,Real.sq_sqrt (zero_le_one.trans z)]
  change ε^2 * ((1-δ)*K + δ*(y*K)) = 3
  unfold y
  field_simp
  ring

theorem even_mean (e : ∀ v, P (-v) = P v) : (∫ v : Velocity, v ∂P.prob) = 0 := by
  rw [PDF.prob,integral_withDensity_eq_integral_toReal_smul P.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.nonneg _)]
  have a := integral_neg_eq_self (fun v : Velocity => P v • v) volume
  simp only [e,smul_neg,integral_neg] at a
  have z : (2:ℝ) • (∫ v : Velocity, P v • v) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact a
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem normal_perturb (p : 0 < ε) (d : δ ∈ Icc (0:ℝ) 1) (e : ∀ v, P (-v) = P v)
    (a : NormalEnergy (dilate p P)) :
    NormalEnergy (dilate p (perturb p d P)) ∧
    (∫ v : Velocity, v ∂(dilate p (perturb p d P)).prob) = 0 := by
  rw [perturb_physical]
  obtain ⟨i,w⟩ := kinetic_mix d a.int Equilibrium.normal.int
  refine ⟨⟨i,?_⟩,even_mean ?_⟩
  · rw [w,a.eq,Equilibrium.normal.eq]
    ring
  intro v
  have z : Equilibrium.law (-v) = Equilibrium.law v := by
    simp [Equilibrium.law,Equilibrium.weight,size,kinetic]
  simp only [mix_apply,z,dilate_apply,smul_neg,e]

end KacLandau.HardScale
end
