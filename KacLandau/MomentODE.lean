import KacLandau.CollisionMoment

/-! # Differential inequality uniform in the moment cutoff -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau

variable {P : PDF Velocity} {M γ : ℝ}

theorem NormalEnergy.size_int (e : NormalEnergy P) : Integrable size P.prob :=
  (integrable_const (1:ℝ)).add e.int

theorem NormalEnergy.size_eq (e : NormalEnergy P) : ∫ x, size x ∂P.prob = 4 := by
  unfold size
  rw [integral_add (integrable_const _) e.int,e.eq]
  norm_num

theorem NormalEnergy.cap_int (e : NormalEnergy P) {w : Velocity → ℝ} {A : ℝ}
    (m : Measurable w) (b : ∀ x, |w x| ≤ A * size x) : Integrable w P.prob :=
  (e.size_int.const_mul A).mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (b x))

theorem PDF.local_le (p : ∀ᵐ x, P x ≤ M) {u : Velocity → ℝ} (i : Integrable u)
    (h : ∀ z, 0 ≤ u z) (v : Velocity) :
    (∫ w, u (v-w) ∂P.prob) ≤ M * ∫ z, u z := by
  rw [P.expect,← integral_sub_left_eq_self u volume v,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (P.nonneg w) (h _))
    ((i.comp_sub_left v).const_mul _) (p.mono fun _ b => mul_le_mul_of_nonneg_right b (h _))

theorem singular_mild : Mild singular := by
  refine ⟨localPow_meas _,1,zero_le_one,fun z => ?_⟩
  rw [abs_of_nonneg (singular_nn _),one_mul]
  exact le_add_of_nonneg_left (pow_nonneg (size_pos _).le _)

def momentRate (M : ℝ) := 480 * (4 + M * (∫ z, singular z))

theorem momentRate_nn (h : 0 ≤ M) : 0 ≤ momentRate M :=
  mul_nonneg (by norm_num) (add_nonneg (by norm_num)
    (mul_nonneg h (integral_nonneg singular_nn)))

namespace MomentCut

variable (c : MomentCut)

theorem W_int (e : NormalEnergy P) : Integrable c.W P.prob :=
  e.cap_int c.growth_W.cont.measurable (A := (c.d⁻¹)^c.q) fun x =>
    (abs_of_pos (c.W_pos x)).le.trans (c.W_cap x)

theorem major_int (e : NormalEnergy P) (d : Rapid P.val) :
    Integrable (fun z : Velocity × Velocity => c.major z.1 z.2) (P.prob.prod P.prob) := by
  have i := (c.W_int e).mul_prod e.size_int
  have j := singular_mild.pair d c.growth_W
  exact (i.add j).congr (ae_of_all _ fun z => by simp only [Pi.add_apply,major]; ring)

theorem major_integral (e : NormalEnergy P) (d : Rapid P.val) (b : ∀ᵐ v, P v ≤ M) :
    (∫ z : Velocity × Velocity, c.major z.1 z.2 ∂P.prob.prod P.prob) ≤
      (4 + M * (∫ z, singular z)) * ∫ x, c.W x ∂P.prob := by
  have i := c.major_int e d
  rw [integral_prod _ i,← integral_const_mul]
  refine integral_mono i.integral_prod_left ((c.W_int e).const_mul _) fun v => ?_
  simp only [major,integral_const_mul]
  rw [integral_add e.size_int (singular_mild.inner_int d v),e.size_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (PDF.local_le b singular_int singular_nn v))
    (c.W_pos _).le

theorem rate (h : Spatial γ P.val) (e : NormalEnergy P) (b : ∀ᵐ v, P v ≤ M) :
    (∫ z, symPair γ c.W z ∂P.prob.prod P.prob) / 2 ≤ momentRate M * ∫ x, c.W x ∂P.prob := by
  have i := c.major_int e h.rap
  have z := integral_mono (h.sym_int c.valid) ((i.add i.swap).const_mul 480)
    (fun z => c.sym_le z.1 z.2 γ h.lower h.upper)
  rw [integral_const_mul] at z
  erw [integral_add i i.swap] at z
  rw [show (∫ x, ((fun z : Velocity × Velocity => c.major z.1 z.2) ∘ Prod.swap) x
      ∂P.prob.prod P.prob) = ∫ z : Velocity × Velocity, c.major z.1 z.2 ∂P.prob.prod P.prob from
        integral_prod_swap (μ := P.prob) (ν := P.prob) (fun z => c.major z.1 z.2)] at z
  unfold momentRate
  linarith only [z,c.major_integral e h.rap b]

end MomentCut

theorem Reference.moment_rate {f : Curve} {a : ScalarField} (h : Reference γ f a)
    (c : MomentCut) {t : ℝ} (p : 0 < t) (b : ∀ᵐ v, f t v ≤ M) :
    deriv (fun s => ∫ v, c.W v ∂(f s).prob) t ≤
      momentRate M * ∫ v, c.W v ∂(f t).prob := by
  rw [(h.weight_deriv c.valid p).deriv]
  exact c.rate (h.spatial p) (h.normal t p.le) b

end KacLandau
end
