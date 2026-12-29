import KacLandau.Integrate

/-! # Removing the spatial cutoff in the dissipation integral -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

namespace Offset
variable (b : Offset) (γ : ℝ) (P : PDF Velocity) (v : Velocity)

def diss (v : Velocity) :=
  b.g P v * (matSq (b.H P v) + b.S P v ^ 2 + b.S P v)

def full (v : Velocity) := br (2 * driftOrder γ) v * b.diss P v

def amount := ∫ v, b.full γ P v

theorem diss_nn : 0 ≤ b.diss P v :=
  mul_nonneg (b.g_pos _ _).le (add_nonneg (add_nonneg (matSq_nn _) (sq_nonneg _)) (b.S_nn _ _))

theorem full_nn : 0 ≤ b.full γ P v := mul_nonneg (br_pos _ _).le (b.diss_nn _ _)

theorem amount_nn : 0 ≤ b.amount γ P := integral_nonneg (b.full_nn _ _)

theorem diss_le : b.diss P v ≤ b.full γ P v :=
  le_mul_of_one_le_left (b.diss_nn _ _) (br_ge (by linarith [driftOrder_nn γ]) _)

theorem e_le : b.e P v ≤ b.diss P v :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg (matSq_nn _) (sq_nonneg _)))
    (b.g_pos _ _).le

theorem fourth_le : b.e P v * b.S P v ≤ b.diss P v := by
  rw [e,diss,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (matSq_nn _)).trans (le_add_of_nonneg_right (b.S_nn _ _))) (b.g_pos _ _).le

theorem H_le : b.g P v * matSq (b.H P v) ≤ b.diss P v :=
  mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (b.S_nn _ _))) (b.g_pos _ _).le

variable {P}
theorem diss_rap (h : Profile P.val) : Rapid (b.diss P) :=
  (b.g_growth h).mul_rapid (((b.H_sq_rap h).add (b.S_rap h).sq).add (b.S_rap h))

theorem full_rap (h : Profile P.val) : Rapid (b.full γ P) :=
  (br_growth _).mul_rapid (b.diss_rap h)

end Offset

variable {γ M N T : ℝ} {f : Curve} {a : ScalarField} (w : Window γ) (b : Offset)

theorem Window.lower_diss (P : PDF Velocity) (v : Velocity) :
    w.U v * b.diss P v ≤ w.total b P v := by
  rw [Offset.diss,← mul_assoc,mul_add,w.JK,Window.total]
  exact add_le_add le_rfl ((mul_assoc _ _ _).le.trans
    (mul_le_mul_of_nonneg_right (w.U_le_Z _) (b.e_nn _ _)))

theorem Regular.time_diss (h : Regular f a) :
    TimeRapid (fun s => b.diss (f s)) :=
  h.time_g b (((h.time_H_sq b).add (h.time_S b).sq).add (h.time_S b))

theorem Regular.time_amount (h : Regular f a) : ContinuousOn (fun t => b.amount γ (f t)) (Ioc 0 T) :=
  fun _ u => (((h.time_diss b).growth_mul (br_growth _)).integral_cont u.1).continuousWithinAt

theorem full_limit {P : PDF Velocity} (p : Profile P.val) {u : ℕ → Window γ}
    (h : Tendsto (fun n => (u n).δ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ v, (u n).U v * b.diss P v) atTop (𝓝 (b.amount γ P)) := by
  refine tendsto_integral_of_dominated_convergence (b.full γ P)
    (fun n => ((u n).U_test.g.mul_rapid (b.diss_rap p)).cont.aestronglyMeasurable)
    (b.full_rap γ p).integrable (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => (Window.Y_tendsto v h _).mul_const _)
  rw [Real.norm_of_nonneg (mul_nonneg ((u n).U_pos _).le (b.diss_nn _ _))]
  exact mul_le_mul_of_nonneg_right ((u n).Y_le _ _) (b.diss_nn _ _)

theorem Horizon.full {T : ℝ} (h : Horizon γ T M N f a) (t : 0 < T)
    (u : FiniteFisher γ (f 0)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ b : Offset,
      IntegrableOn (fun s => b.amount γ (f s)) (Ioc 0 T) ∧
      (∫ s in Ioc 0 T, b.amount γ (f s)) ≤ E := by
  obtain ⟨E,n,d⟩ := h.dissipation t u
  refine ⟨E,n,fun b => ?_⟩
  let r : ℕ → Window γ := fun i => ⟨h.ref.lower,h.ref.upper,shrink i,shrink_pos i⟩
  let X : ℕ → ℝ → ℝ := fun i s => ∫ v, (r i).U v * b.diss (f s) v
  have nn (i s) : 0 ≤ X i s := integral_nonneg fun _ =>
    mul_nonneg ((r i).U_pos _).le (b.diss_nn _ _)
  have l (i) : X i ≤ᵐ[volume.restrict (Ioc 0 T)] fun s => ∫ v, (r i).total b (f s) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have p := h.ref.profile hs.1
    exact integral_mono ((r i).U_test.g.mul_rapid (b.diss_rap p)).integrable
      ((r i).total_int b p) ((r i).lower_diss b (f s))
  have k (i) : IntegrableOn (X i) (Ioc 0 T) := by
    have c : ContinuousOn (X i) (Ioc 0 T) := fun _ e =>
      (((h.ref.time_diss b).growth_mul (r i).U_test.g).integral_cont e.1).continuousWithinAt
    exact Integrable.mono_nonneg (d (r i) b).1 (c.aestronglyMeasurable measurableSet_Ioc)
      (ae_of_all _ (nn i)) (l i)
  refine integral_limit_bound (u := X) ?_ k (fun i => ae_of_all _ (nn i))
    (fun i => (integral_mono_ae (k i) (d (r i) b).1 (l i)).trans (d (r i) b).2)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact full_limit b (h.ref.profile hs.1) (u := r) shrink_lim

end KacLandau
end
