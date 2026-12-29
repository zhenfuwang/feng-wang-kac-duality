import KacLandau.FisherIdentity

/-! # Terms of zero integral in the entropy production estimates -/

noncomputable section
open Finset MeasureTheory
namespace KacLandau

structure NullIntegral (u : Velocity → ℝ) : Prop where
  int : Integrable u
  zero : (∫ x, u x) = 0

theorem ShortTest.mul {f g : Velocity → ℝ} (a : ShortTest f) (b : ShortTest g) :
    ShortTest (fun v => f v * g v) := by
  refine ⟨a.d.mul b.d,a.r.mul b.r,fun i => ?_⟩
  rw [show dx i (fun v => f v * g v) = _ from funext fun v => dx_mul i v a.d b.d]
  exact (a.r.mul (b.r₁ i)).add (b.r.mul (a.r₁ i))

theorem WeightTest.mul_short {W f : Velocity → ℝ} (w : WeightTest W) (a : ShortTest f) :
    ShortTest (fun v => W v * f v) := by
  refine ⟨w.d.mul a.d,w.g.mul_rapid a.r,fun i => ?_⟩
  rw [show dx i (fun v => W v * f v) = _ from funext fun v => dx_mul i v w.d a.d]
  exact (w.g.mul_rapid (a.r₁ i)).add (a.r.mul_growth (w.g₁ i))

theorem short_ibp {F : Axis → Velocity → ℝ} {u : Velocity → ℝ}
    (a : ∀ i, ShortTest (F i)) (d : Differentiable ℝ u) (g : Growth u) (h : ∀ i, Growth (dx i u)) :
    NullIntegral (fun v => (∑ i, F i v * dx i u v) + divergence F v * u v) := by
  have l (i) : Integrable (fun v => F i v * dx i u v) := ((a i).r.mul_growth (h i)).integrable
  have r (i) : Integrable (fun v => dx i (F i) v * u v) := ((a i).r₁ i |>.mul_growth g).integrable
  simp only [divergence,sum_mul]
  have b := integrable_finsetSum univ (fun i _ => l i)
  have c := integrable_finsetSum univ (fun i _ => r i)
  refine ⟨b.add c,?_⟩
  rw [integral_add b c,integral_finsetSum _ (fun i _ => l i),
    integral_finsetSum _ (fun i _ => r i),← sum_add_distrib]
  exact sum_eq_zero fun i _ => by
    rw [ibp' i (a i).d d (a i).r ((a i).r₁ _) g (h i),neg_add_cancel]

theorem Spatial.zero_diffusion {γ : ℝ} {f W u : Velocity → ℝ}
    (s : Spatial γ f) (w : WeightTest W) (a : RapidTest u) :
    NullIntegral (fun v => W v * contract (aBar γ f v) (second u v) -
      (adjoint γ f W v + W v * cBar γ f v) * u v) := by
  have l : Integrable (fun v => W v * contract (aBar γ f v) (second u v)) :=
    (w.g.mul_rapid (rapid_sum univ (h := fun i v => ∑ j, aBar γ f v i j * second u v i j)
      fun i _ => rapid_sum univ (h := fun j v => aBar γ f v i j * second u v i j)
        fun j _ => (s.ga i j).mul_rapid ((a.derivatives j).r₁ i))).integrable
  have r := (((s.adj_growth w).add (w.g.mul s.gc)).mul_rapid a.r).integrable
  exact ⟨l.sub r, by rw [integral_sub l r,s.twice_ibp w a,sub_self]⟩

namespace Offset

variable (b : Offset) (P : PDF Velocity) (W R : Velocity → ℝ) (v : Velocity)

/-- div (W ∇ log (f+ε)). -/
def tr (v : Velocity) := divergence (fun i x => W x * b.p P i x) v

theorem tr_sum (a : Profile P.val) (w : WeightTest W) :
    b.tr P W v = ∑ i, (W v * b.H P v i i + b.p P i v * dx i W v) := by
  unfold tr divergence H
  exact sum_congr rfl fun i _ => dx_mul i v w.d (b.p_diff i a)

theorem tr_rap (a : Profile P.val) (w : WeightTest W) : Rapid (b.tr P W) :=
  rapid_sum univ (h := fun i => dx i (fun x => W x * b.p P i x))
    fun i _ => (w.mul_short (b.p_short i a)).r₁ i

theorem div_product (a : Profile P.val) (w : WeightTest W) (d : Differentiable ℝ R) :
    divergence (fun i x => W x * b.p P i x * R x) v =
      (∑ i, W v * b.p P i v * dx i R v) + R v * b.tr P W v := by
  unfold tr divergence
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => dx_mul i v (w.d.fun_mul (b.p_diff i a)) d

theorem mul_p (R : ℝ) : (∑ i, W v * b.p P i v * R * dx i P.val v) = W v * b.e P v * R := by
  rw [← b.sum_p,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem weight_p : (∑ i, W v * b.p P i v * dx i P.val v) = W v * b.e P v := by
  simpa using b.mul_p P W v 1

theorem zero_tr (a : Profile P.val) (w : WeightTest W) :
    NullIntegral (fun v => W v * b.e P v + b.tr P W v * P v) := by
  have k := short_ibp (F := fun i x => W x * b.p P i x) (fun i => w.mul_short (b.p_short i a))
    a.diff a.rap.growth (fun i => (a.rap_dx i).growth)
  simpa only [b.weight_p,tr] using k

theorem zero_S (a : Profile P.val) (w : WeightTest W) :
    NullIntegral (fun v => W v * b.e P v * b.S P v +
      ((∑ i, W v * b.p P i v * dx i (b.S P) v) + b.S P v * b.tr P W v) * P v) := by
  have s : ShortTest (b.S P) := ⟨b.S_diff a,b.S_rap a,fun i => b.dx_S_rap i a⟩
  have k := short_ibp (F := fun i x => W x * b.p P i x * b.S P x)
    (fun i => (w.mul_short (b.p_short i a)).mul s) a.diff a.rap.growth (fun i => (a.rap_dx i).growth)
  simpa only [b.mul_p,b.div_product P W _ _ a w s.d] using k

theorem zero_c {γ : ℝ} (a : Spatial γ P.val) (w : WeightTest W) :
    NullIntegral (fun v => W v * P v * b.react γ P v +
      (W v * b.e P v + P v * b.tr P W v) * cBar γ P.val v) := by
  have k := short_ibp (F := fun i x => W x * b.p P i x * P x)
    (fun i => (w.mul_short (b.p_short i a.toProfile)).mul a.short) a.dc a.gc a.gdc
  have h (x) : (∑ i, W x * b.p P i x * P x * dx i (cBar γ P.val) x) =
      W x * P x * b.react γ P x := by
    rw [react,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simpa only [h,b.div_product P W P.val _ a.toProfile w a.diff,b.weight_p] using k

end Offset
end KacLandau
end
