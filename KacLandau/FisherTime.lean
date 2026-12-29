import KacLandau.Uniform

/-! # Time differentiation on the open positive half line -/

noncomputable section
open Finset MeasureTheory
namespace KacLandau

theorem TimeRapid.sum3 {u : Axis → ScalarField} (h : ∀ i, TimeRapid (u i)) :
    TimeRapid (fun s v => ∑ i, u i s v) := by
  simp only [Axis,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem TimeRapid.growth_mul {u : ScalarField} {W : Velocity → ℝ} (h : TimeRapid u)
    (d : Growth W) : TimeRapid (fun s v => W v * u s v) := by
  simpa only [mul_comm _ (W _)] using h.mul_growth d

namespace Regular

variable {f : Curve} {a : ScalarField} (h : Regular f a) (b : Offset)
    (i j : Axis) {t : ℝ} (p : 0 < t) (v : Velocity)
include h

theorem time_dx : TimeRapid (fun t => dx i (f t).val) := h.rap₁.apply (basis i)

theorem time_hess : TimeRapid (fun t x => hess (f t).val x i j) :=
  (h.rap₂.apply (basis i)).apply (basis j)

theorem time_g {u : ScalarField} (d : TimeRapid u) :
    TimeRapid (fun s x => b.g (f s) x * u s x) := by
  simp only [Offset.g,add_mul]
  exact (h.rap.mul d).add (d.growth_mul (growth_const _))

theorem time_p : TimeRapid (fun s => b.p (f s) i) :=
  (h.time_dx i).div h.rap b.pos fun s => (f s).nonneg

theorem time_H : TimeRapid (fun s x => b.H (f s) x i j) := by
  have m := ((h.time_hess i j).div h.rap b.pos (fun s => (f s).nonneg)).sub
    ((h.time_p b i).mul (h.time_p b j))
  have e (s : ℝ) (d : 0 < s) (x : Velocity) := b.H_eq x i j (h.profile d)
  refine m.major (fun s d => (b.H_rap i j (h.profile d)).cont) (fun s d x => ?_)
    (fun s d x => by rw [e s d x]; exact le_rfl)
  exact (m.time s d x).congr (Filter.Eventually.mono (lt_mem_nhds d)
    fun r hr => (e r hr x).symm)

theorem time_S : TimeRapid (fun s => b.S (f s)) :=
  TimeRapid.sum3 (u := fun i s v => b.p (f s) i v ^ 2) fun i => (h.time_p b i).sq

theorem time_e : TimeRapid (fun s => b.e (f s)) := h.time_g b (h.time_S b)

theorem time_de : TimeRapid (fun s => b.de (f s) (a s)) :=
  TimeRapid.sum3 (u := fun i s => b.part (f s) (a s) i) fun i =>
    (((h.time_p b i).growth_mul (growth_const _)).mul (h.dt₁.apply (basis i))).sub
      ((h.time_p b i).sq.mul h.dt)

theorem time_H_sq : TimeRapid (fun s v => matSq (b.H (f s) v)) :=
  TimeRapid.sum3 (u := fun i s v => vecSq (b.H (f s) v i)) fun i =>
    TimeRapid.sum3 (u := fun j s v => b.H (f s) v i j ^ 2) fun j => (h.time_H b i j).sq

theorem time_total {γ : ℝ} (w : Window γ) : TimeRapid (fun s => w.total b (f s)) := by
  unfold Window.total Window.J Window.K Window.L
  simp only [mul_assoc]
  simpa only [mul_assoc] using ((((h.time_g b (h.time_H_sq b)).growth_mul w.U_test.g).add
    (((h.time_e b).growth_mul w.U_test.g).mul (h.time_S b))).add
      ((h.time_e b).growth_mul w.Z_test.g))

include p

theorem dt_short : ShortTest (a t) :=
  ⟨(h.smoothDot t p).differentiable (by norm_cast),h.dt.at_time p,
    fun i => (h.dt₁.at_time p).apply (basis i)⟩

theorem deriv_e : HasDerivAt (fun s => b.e (f s) v) (b.de (f t) (a t) v) t := by
  simp_rw [← b.sum_p]
  apply HasDerivAt.fun_sum (A := fun i s => b.p (f s) i v * dx i (f s).val v)
    (A' := fun i => b.part (f t) (a t) i v)
  intro i _
  have y : HasDerivAt (fun s => dx i (f s).val v) (dx i (a t) v) t := h.mixed t p v i
  have z : HasDerivAt (fun s => b.g (f s) v) (a t v) t := (h.deriv t p v).add_const _
  have d := b.g_pos (f t) v
  convert (y.div z d.ne').mul y using 1 <;> try rfl
  unfold Offset.part Offset.p
  simp only [Pi.div_apply]
  field_simp
  ring

theorem deriv_I {γ : ℝ} (w : Window γ) :
    HasDerivAt (fun s => ∫ v, w.I b (f s) v) (∫ v, w.W v * b.de (f t) (a t) v) t :=
  ((h.time_e b).growth_mul w.W_test.g).integral_deriv
    ((h.time_de b).growth_mul w.W_test.g) (fun _ e x => (h.deriv_e b e x).const_mul _) p

end Regular
end KacLandau
end
