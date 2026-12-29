import KacLandau.Decay
import KacLandau.Differentials
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Convolutions with locally singular, polynomially bounded kernels -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace KacLandau

theorem size_sub (v z : Velocity) : size (v-z) ≤ 2 * size v * size z := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v z) 2
  unfold size kinetic
  nlinarith [sq_nonneg (‖v‖-‖z‖),mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖z‖)]

theorem size_add (v z : Velocity) : size (v+z) ≤ 2 * size v * size z := by
  simpa [size,kinetic] using size_sub v (-z)

def rough (z : Velocity) := size z ^ 3 + singular z

theorem rough_ge (z : Velocity) : 1 ≤ rough z :=
  (one_le_pow₀ (size_ge z)).trans (le_add_of_nonneg_right (singular_nn z))

theorem rough_pos (z) : 0 < rough z := zero_lt_one.trans_le (rough_ge z)

@[fun_prop] theorem rough_meas : Measurable rough :=
  (size_cont.measurable.pow_const _).add (localPow_meas _)

theorem rough_power {p : ℝ} (l : -2 ≤ p) (r : p ≤ 3) (z : Velocity) :
    ‖z‖ ^ p ≤ rough z := by
  rcases lt_or_ge ‖z‖ 1 with h|h
  · exact (power_near l h).trans (add_le_add_left (one_le_pow₀ (size_ge z)) _)
  refine (Real.rpow_le_rpow_of_exponent_le h r).trans ?_
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size z) _).trans
    (le_add_of_nonneg_right (singular_nn z))

theorem rough_int : Integrable (fun z => rough z / size z ^ 5) := by
  have m : Measurable (fun z => rough z / size z ^ 5) := by fun_prop
  refine (decay_int.add singular_int).mono' m.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h := size_pos z
  rw [Real.norm_of_nonneg (div_nonneg (rough_pos z).le (pow_nonneg h.le _)),
    rough,add_div,Pi.add_apply]
  refine add_le_add (le_of_eq ?_) (div_le_self (singular_nn z) (one_le_pow₀ (size_ge z)))
  unfold decay
  field_simp

/-- Covers the entries of a, b and the first derivatives of a,
including the singularity of order -2. -/
structure Mild (K : Velocity → ℝ) : Prop where
  meas : Measurable K
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |K z| ≤ C * rough z

theorem rough_mild : Mild rough :=
  ⟨rough_meas,1,zero_le_one,fun z => by rw [abs_of_pos (rough_pos z),one_mul]⟩

def convolve (K f : Velocity → ℝ) (v : Velocity) := ∫ z, K z * f (v-z)

theorem convolve_eq (K f : Velocity → ℝ) (v : Velocity) :
    convolve K f v = ∫ w, K (v-w) * f w := by
  simpa only [sub_sub_cancel,convolve] using
    (integral_sub_left_eq_self (fun w => K (v-w) * f w) volume v)

variable {K f : Velocity → ℝ} {E : Type*} [NormedAddCommGroup E] {g : Velocity → E}

theorem Rapid.shift_est (h : Rapid g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v z, ‖g (v-z)‖ ≤ C * size v ^ k / size z ^ k := by
  obtain ⟨A,a,b⟩ := h.bound k
  refine ⟨A*2^k,by positivity,fun v z => (b (v-z)).trans ?_⟩
  have d : size z ≤ 2 * size v * size (v-z) := by simpa using size_sub v (v-z)
  rw [div_le_div_iff₀ (pow_pos (size_pos _) _) (pow_pos (size_pos _) _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le d k) a).trans_eq ?_
  rw [mul_pow,mul_pow]
  ring

namespace Mild

theorem abs (a : Mild K) : Mild (fun z => |K z|) := by
  obtain ⟨C,c,b⟩ := a.bound
  exact ⟨by have := a.meas; fun_prop,C,c,by simpa only [abs_abs] using b⟩

theorem weighted (a : Mild K) : Integrable (fun z => |K z| / size z ^ 5) := by
  obtain ⟨C,c,b⟩ := a.bound
  have m : Measurable (fun z => |K z| / size z ^ 5) := by have := a.meas; fun_prop
  refine (rough_int.const_mul C).mono' m.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (size_pos _).le _)),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (b z) (pow_nonneg (size_pos _).le _)

theorem dominate (_a : Mild K) (h : Rapid g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v z, |K z| * ‖g (v-z)‖ ≤ C * size v ^ 5 * (|K z| / size z ^ 5) := by
  obtain ⟨C,c,b⟩ := h.shift_est 5
  refine ⟨C,c,fun v z => (mul_le_mul_of_nonneg_left (b v z) (abs_nonneg (K z))).trans_eq ?_⟩
  ring

theorem dom_at (a : Mild K) (h : Rapid g) (v : Velocity) :
    ∃ H : Velocity → ℝ, Integrable H ∧
      ∀ u ∈ {x | size x < size v + 1}, ∀ z, |K z| * ‖g (u-z)‖ ≤ H z := by
  obtain ⟨C,c,b⟩ := a.dominate h
  refine ⟨_,a.weighted.const_mul (C * (size v + 1)^5),fun u hu z => (b u z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _).le (le_of_lt hu) _) c)
    (div_nonneg (abs_nonneg _) (pow_nonneg (size_pos _).le _))

theorem int (a : Mild K) (h : Rapid f) (v : Velocity) :
    Integrable (fun z => K z * f (v-z)) := by
  obtain ⟨C,_,b⟩ := a.dominate h
  have m : Measurable (fun z => K z * f (v-z)) := by
    have := a.meas
    have := h.cont
    fun_prop
  refine (a.weighted.const_mul (C * size v ^ 5)).mono' m.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact b v z

theorem int' (a : Mild K) (h : Rapid f) (v : Velocity) :
    Integrable (fun w => K (v-w) * f w) := by
  simpa only [sub_sub_cancel] using (a.int h v).comp_sub_left v

theorem growth (a : Mild K) (h : Rapid f) : Growth (convolve K f) := by
  obtain ⟨C,c,b⟩ := a.dominate h
  constructor
  · refine continuous_iff_continuousAt.mpr fun v => ?_
    obtain ⟨H,i,d⟩ := a.dom_at h v
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun x => (a.int h x).1) ?_ i ?_
    · filter_upwards [size_cont.continuousAt.eventually
        (gt_mem_nhds (by linarith : size v < size v + 1))] with u hu
      exact ae_of_all _ fun z => by rw [norm_mul,Real.norm_eq_abs]; exact d u hu z
    · exact ae_of_all _ fun z => (show Continuous (fun x => K z * f (x-z)) by
        have := h.cont; fun_prop).continuousAt
  · let L := ∫ z, |K z| / size z ^ 5
    have n : 0 ≤ L := integral_nonneg fun _ => div_nonneg (abs_nonneg _)
      (pow_nonneg (size_pos _).le _)
    refine ⟨5,C*L,mul_nonneg c n,fun x => ?_⟩
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono (a.int h x).norm
      (a.weighted.const_mul (C * size x ^ 5)) (fun z => ?_)).trans_eq ?_
    · rw [norm_mul,Real.norm_eq_abs]
      exact b x z
    rw [integral_const_mul]
    unfold L
    ring

theorem deriv (a : Mild K) (h : Rapid f) (d : Differentiable ℝ f)
    (r : Rapid (fderiv ℝ f)) (v : Velocity) :
    HasFDerivAt (convolve K f) (∫ z, K z • fderiv ℝ f (v-z)) v := by
  obtain ⟨H,i,b⟩ := a.dom_at r v
  have m : Measurable (fun z => K z • fderiv ℝ f (v-z)) := by
    have := r.cont
    have := a.meas
    fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u z => K z * f (u-z)) (F' := fun u z => K z • fderiv ℝ f (u-z))
    (size_cont.continuousAt.eventually (gt_mem_nhds (by linarith : size v < size v+1)))
    (.of_forall fun x => (a.int h x).1) (a.int h v) m.aestronglyMeasurable
    (ae_of_all _ fun z u hu => ?_) i (ae_of_all _ fun z u _ => ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact b u hu z
  · simpa only [id_eq,ContinuousLinearMap.comp_id,Function.comp_def] using
      (((d (u-z)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const z)).const_mul (K z))

theorem diff (a : Mild K) (h : Rapid f) (d : Differentiable ℝ f)
    (r : Rapid (fderiv ℝ f)) : Differentiable ℝ (convolve K f) :=
  fun v => (a.deriv h d r v).differentiableAt

theorem dir_eq (a : Mild K) (h : Rapid f) (d : Differentiable ℝ f)
    (r : Rapid (fderiv ℝ f)) (u : Velocity) :
    dir u (convolve K f) = convolve K (dir u f) := by
  funext v
  have m : Measurable (fun z => K z • fderiv ℝ f (v-z)) := by
    have := r.cont
    have := a.meas
    fun_prop
  obtain ⟨H,i,b⟩ := a.dom_at r v
  have j : Integrable (fun z => K z • fderiv ℝ f (v-z)) :=
    i.mono' m.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_smul,Real.norm_eq_abs]
      exact b v (by change size v < size v + 1; linarith) z)
  rw [dir,(a.deriv h d r v).fderiv,ContinuousLinearMap.integral_apply j]
  rfl

theorem product_int (a : Mild K) (h : Rapid f) {g : Velocity → ℝ} (b : Rapid g) :
    Integrable (fun z : Velocity × Velocity => f z.1 * (K (z.1-z.2) * g z.2)) := by
  have m : Measurable (fun z : Velocity × Velocity => f z.1 * (K (z.1-z.2) * g z.2)) := by
    have := a.meas
    have := b.cont
    have := h.cont
    fun_prop
  refine (integrable_prod_iff (μ := volume) (ν := volume) m.aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun x => (a.int' b x).const_mul (f x),?_⟩
  refine (h.abs.mul_growth (a.abs.growth b.abs)).integrable.congr
    (ae_of_all _ fun x => ?_)
  simp only [convolve_eq,Real.norm_eq_abs,abs_mul,integral_const_mul]

end Mild
end KacLandau
end
