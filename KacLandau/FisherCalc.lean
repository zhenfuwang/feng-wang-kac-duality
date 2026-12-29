import KacLandau.LogGrad

/-! # Chain rule for the Fisher density and its second spatial derivatives -/

noncomputable section
open Finset
open scoped ContDiff
namespace KacLandau

structure Third (f : Velocity → ℝ) : Prop extends Profile f where
  c : ∀ i, ContDiff ℝ 2 (dx i f)
  r : ∀ i j k, Rapid (dx k (fun v => hess f v i j))

theorem Regular.third {f : Curve} {a : ScalarField} {t : ℝ}
    (h : Regular f a) (p : 0 < t) : Third (f t).val := by
  refine ⟨h.profile p,fun i => ?_,fun i j k => ((h.rap₃ i j).at_time p).apply (basis k)⟩
  exact ((h.smooth t p).fderiv_right (m := 2) (by norm_cast)).clm_apply contDiff_const

namespace Third

variable {f : Velocity → ℝ} (h : Third f) (v : Velocity) (i j k : Axis)
include h

theorem hess_diff : Differentiable ℝ (fun x => hess f x i j) := by
  rw [← show dx i (dx j f) = _ from funext fun x => dx_dx i j x h.smooth]
  exact (dir_d _ (h.c j)).differentiable (by decide)

theorem ddd :
    dx i (dx j (dx k f)) v = dx k (fun x => hess f x i j) v := by
  rw [show dx j (dx k f) = dx k (dx j f) from funext fun v => dx_swap h.smooth v j k,
    dx_swap (h.c j),show dx i (dx j f) = _ from funext fun x => dx_dx i j x h.smooth]

theorem short_dx (i : Axis) : RapidTest (dx i f) := by
  refine ⟨h.rapidTest.derivatives i,fun j =>
    ⟨(dir_d _ (h.c i)).differentiable (by decide), h.rap_dxdx j i,fun k => ?_⟩⟩
  rw [show dx j (dx i f) = _ from funext fun x => dx_dx j i x h.smooth]
  exact h.r _ _ _

end Third

namespace Offset

variable (b : Offset) (P : PDF Velocity) (u : Velocity → ℝ) (v : Velocity) (i j k : Axis)

def part (k : Axis) (v : Velocity) :=
  2 * b.p P k v * dx k u v - b.p P k v ^ 2 * u v

def de (v : Velocity) := ∑ k, b.part P u k v

theorem de_eq :
    b.de P u v = (∑ k, 2 * b.p P k v * dx k u v) - b.S P v * u v := by
  simp only [de,part,sum_sub_distrib,S,sum_mul]

variable {P u}

theorem part_short (a : Profile P.val) (d : RapidTest u) : ShortTest (b.part P u k) := by
  have e := d.derivatives k
  have c := b.p_short k a
  refine ⟨(((differentiable_const _).mul c.d).mul e.d).sub ((c.d.pow _).mul d.d),
    (((growth_const _).mul_rapid c.r).mul e.r).sub (c.r.sq.mul d.r), fun i => ?_⟩
  have r : dx i (b.part P u k) = fun x =>
      2*b.p P k x * dx i (dx k u) x + dx k u x * (2*dx i (b.p P k) x) -
        (b.p P k x ^ 2 * dx i u x + u x * (2*b.p P k x * dx i (b.p P k) x)) := by
    funext x
    unfold part
    rw [dx_sub _ _ (((differentiable_const _).fun_mul c.d).fun_mul e.d)
      ((c.d.fun_pow _).fun_mul d.d),dx_mul _ _ ((differentiable_const _).fun_mul c.d) e.d,
      dx_mul _ _ (c.d.fun_pow _) d.d,dx_sq _ _ c.d,dx_const_mul _ _ _ c.d]
  rw [r]
  have m := (growth_const (2:ℝ)).mul_rapid c.r
  exact ((m.mul (e.r₁ i)).add (e.r.mul ((growth_const _).mul_rapid (c.r₁ i)))).sub
    ((c.r.sq.mul (d.r₁ i)).add (d.r.mul (m.mul (c.r₁ i))))

theorem de_short (a : Profile P.val) (d : RapidTest u) : ShortTest (b.de P u) := by
  have s (i) := b.part_short i a d
  refine ⟨Differentiable.fun_sum (A := b.part P u) fun i _ => (s i).d,
    rapid_sum univ (h := b.part P u) fun i _ => (s i).r,fun j => ?_⟩
  rw [show dx j (b.de P u) = _ from
    funext fun v => dx_sum j v univ (h := b.part P u) fun i _ => (s i).d]
  exact rapid_sum univ (h := fun i => dx j (b.part P u i)) fun i _ => (s i).r₁ j

theorem dx_e (a : Profile P.val) : dx i (b.e P) v = b.de P (dx i P.val) v := by
  rw [show b.e P = _ from (funext (b.sum_p P)).symm,
    dx_sum _ _ univ (h := fun k v => b.p P k v * dx k P.val v)
      (fun k _ => (b.p_diff k a).fun_mul (a.dx_diff k))]
  apply sum_congr rfl
  intro k _
  rw [part,dx_mul _ _ (b.p_diff k a) (a.dx_diff k),dx_dx _ _ _ a.smooth,
    dx_dx _ _ _ a.smooth,hess_symm a.smooth v k i]
  change _ + _ * b.H P v i k = _
  rw [b.hess_eq v i k a, ← b.g_mul P v k,← b.g_mul P v i]
  ring

theorem dx_dx_e (a : Third P.val) :
    dx i (dx j (b.e P)) v =
      b.de P (fun x => hess P.val x i j) v +
      ∑ k, 2 * b.g P v * b.H P v i k * b.H P v j k := by
  rw [show dx j (b.e P) = _ from funext fun x => b.dx_e x j a.toProfile,
    show b.de P (dx j P.val) = _ from rfl (a := fun x => ∑ k, b.part P (dx j P.val) k x),
    dx_sum _ _ univ (h := b.part P (dx j P.val))
      (fun k _ => (b.part_short k a.toProfile (a.short_dx j)).d),de,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have p := b.p_diff k a.toProfile
  have d := a.dx_diff j
  have t := (a.short_dx j).derivatives k
  unfold part
  rw [dx_sub _ _ (((differentiable_const _).fun_mul p).fun_mul t.d)
    ((p.fun_pow _).fun_mul d),dx_mul _ _ ((differentiable_const _).fun_mul p) t.d,
    dx_mul _ _ (p.fun_pow _) d,dx_sq _ _ p,dx_const_mul _ _ _ p]
  rw [show dx k (dx j P.val) = dx j (dx k P.val) from funext fun x => dx_swap a.smooth x k j,
    a.ddd v i j k,dx_dx _ _ _ a.smooth,dx_dx _ _ _ a.smooth,b.hess_eq v j k a.toProfile,← b.g_mul P v j]
  unfold H
  ring

theorem e_test (a : Third P.val) : RapidTest (b.e P) := by
  have k (i) : ShortTest (dx i (b.e P)) := by
    rw [show dx i (b.e P) = _ from funext fun x => b.dx_e x i a.toProfile]
    exact b.de_short a.toProfile (a.short_dx i)
  exact ⟨⟨b.e_diff a.toProfile,b.e_rap a.toProfile,fun i => (k i).r⟩,k⟩

end Offset
end KacLandau
end
