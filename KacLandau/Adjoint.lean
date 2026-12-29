import KacLandau.Landau
import KacLandau.TestWeight

/-! # Adjoint of the frozen diffusion on rapidly decreasing functions -/

noncomputable section
open Finset MeasureTheory
namespace KacLandau

structure ShortTest (u : Velocity → ℝ) : Prop where
  d : Differentiable ℝ u
  r : Rapid u
  r₁ : ∀ i, Rapid (dx i u)

structure RapidTest (u : Velocity → ℝ) : Prop extends ShortTest u where
  derivatives : ∀ j, ShortTest (dx j u)

theorem Profile.short {f : Velocity → ℝ} (h : Profile f) : ShortTest f :=
  ⟨h.diff,h.rap,h.rap_dx⟩

theorem Profile.rapidTest {f : Velocity → ℝ} (h : Profile f) : RapidTest f :=
  ⟨h.short,fun i => ⟨h.dx_diff i,h.rap_dx i,fun j => h.rap_dxdx j i⟩⟩

structure VectorTest (F : Axis → Velocity → ℝ) : Prop where
  d : ∀ i, Differentiable ℝ (F i)
  g : ∀ i, Growth (F i)
  g₁ : ∀ i, Growth (dx i (F i))

def divergence (F : Axis → Velocity → ℝ) (x : Velocity) := ∑ i, dx i (F i) x

theorem VectorTest.gdiv {F : Axis → Velocity → ℝ} (h : VectorTest F) : Growth (divergence F) :=
  growth_sum univ (h := fun i => dx i (F i)) (fun i _ => h.g₁ i)

theorem VectorTest.ibp {F : Axis → Velocity → ℝ} (h : VectorTest F)
    {u : Velocity → ℝ} (p : ShortTest u) :
    (∫ v, ∑ i, F i v * dx i u v) = -∫ v, divergence F v * u v := by
  simp only [divergence,sum_mul]
  rw [integral_finsetSum _ (fun i _ => ((h.g i).mul_rapid (p.r₁ i)).integrable),
    integral_finsetSum _ (fun i _ => ((h.g₁ i).mul_rapid p.r).integrable),
    ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => KacLandau.ibp i (h.d i) p.d (h.g i) (h.g₁ i) p.r (p.r₁ i)

def leftFlux (γ : ℝ) (f W : Velocity → ℝ) (j : Axis) (v : Velocity) :=
  (∑ i, aBar γ f v i j * dx i W v) + W v * bBar γ f v j

def adjoint (γ : ℝ) (f W : Velocity → ℝ) (v : Velocity) :=
  contract (aBar γ f v) (second W v) + 2 * dot (bBar γ f v) (grad W v)

namespace Spatial

variable {γ : ℝ} {f W u : Velocity → ℝ}
    (h : Spatial γ f) (a : WeightTest W) (i j : Axis) (v : Velocity)
include h a

theorem col : VectorTest (fun i x => W x * aBar γ f x i j) := by
  refine ⟨fun i => a.d.mul (h.da i j),fun i => a.g.mul (h.ga i j),fun i => ?_⟩
  rw [show dx i (fun x => W x * aBar γ f x i j) = _ from
    funext fun x => dx_mul i x a.d (h.da i j),h.dx_a]
  exact (a.g.mul (h.gda i j i)).add ((h.ga i j).mul (a.g₁ i))

theorem col_div :
    divergence (fun i x => W x * aBar γ f x i j) v = leftFlux γ f W j v := by
  simp only [divergence,dx_mul _ _ a.d (h.da _ _),h.dx_a,sum_add_distrib,← mul_sum,
    h.divA',leftFlux,add_comm]

theorem dleft : Differentiable ℝ (leftFlux γ f W j) :=
  (Differentiable.fun_sum (A := fun i x => aBar γ f x i j * dx i W x) (u := univ)
    (fun i _ => (h.da i j).mul (a.d₁ i))).add (a.d.mul (h.db j))

theorem dx_left :
    dx j (leftFlux γ f W j) v =
      (∑ i, (aBar γ f v i j * dx j (dx i W) v + dx i W v * dA γ f v j i j)) +
      (W v * dB γ f v j j + bBar γ f v j * dx j W v) := by
  have m (i : Axis) : Differentiable ℝ (fun x => aBar γ f x i j * dx i W x) :=
    (h.da i j).mul (a.d₁ i)
  have p : Differentiable ℝ (fun x => W x * bBar γ f x j) := a.d.mul (h.db j)
  unfold leftFlux
  rw [dx_add _ _ (Differentiable.fun_sum (A := fun i x => aBar γ f x i j * dx i W x)
    (u := univ) (fun i _ => m i)) p,dx_sum _ _ _ (h := fun i x => aBar γ f x i j * dx i W x)
      (fun i _ => m i),dx_mul _ _ a.d (h.db j),h.dx_b]
  congr 1
  exact sum_congr rfl fun i _ => by rw [dx_mul _ _ (h.da i j) (a.d₁ i),h.dx_a]

theorem left_vector : VectorTest (leftFlux γ f W) := by
  refine ⟨h.dleft a,fun j => ?_,fun j => ?_⟩
  · rw [show leftFlux γ f W j = _ from funext fun x => (h.col_div a j x).symm]
    exact (h.col a j).gdiv
  rw [show dx j (leftFlux γ f W j) = _ from funext fun x => h.dx_left a j x]
  exact (growth_sum univ (h := fun i x =>
    aBar γ f x i j * dx j (dx i W) x + dx i W x * dA γ f x j i j)
    (fun i _ => ((h.ga i j).mul (a.g₂ j i)).add ((a.g₁ i).mul (h.gda i j j)))).add
      ((a.g.mul (h.gdb j j)).add ((h.gb j).mul (a.g₁ j)))

theorem left_div :
    divergence (leftFlux γ f W) v = adjoint γ f W v + W v * cBar γ f v := by
  have e : (∑ j, ∑ i, dx i W v * dA γ f v j i j) =
      ∑ i, bBar γ f v i * dx i W v := by
    rw [sum_comm]
    simp_rw [← mul_sum,h.divA,mul_comm (dx _ W v)]
  have s : (∑ j, ∑ i, aBar γ f v i j * dx j (dx i W) v) =
      contract (aBar γ f v) (second W v) :=
    sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [aBar_symm]; rfl
  simp only [divergence,h.dx_left a,sum_add_distrib,s,e,← mul_sum,adjoint,cBar,dot]
  simp only [dx_grad]
  ring

theorem twice_ibp (p : RapidTest u) :
    (∫ v, W v * contract (aBar γ f v) (second u v)) =
      ∫ v, (adjoint γ f W v + W v * cBar γ f v) * u v := by
  let L (j : Axis) (v : Velocity) := ∑ i, (W v * aBar γ f v i j) * dx i (dx j u) v
  have I (j : Axis) : Integrable (L j) := integrable_finsetSum _ fun i _ =>
    (((h.col a j).g i).mul_rapid ((p.derivatives j).r₁ i)).integrable
  have J (j : Axis) : Integrable (fun v => leftFlux γ f W j v * dx j u v) :=
    (((h.left_vector a).g j).mul_rapid (p.r₁ j)).integrable
  have eq (j) : (∫ v, L j v) = -∫ v, leftFlux γ f W j v * dx j u v := by
    simpa only [L,h.col_div a] using (h.col a j).ibp (p.derivatives j)
  have e (v) : W v * contract (aBar γ f v) (second u v) = ∑ j, L j v := by
    simp only [contract,second,mul_sum,L,mul_assoc]
    rw [sum_comm]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => I j]
  simp only [eq,sum_neg_distrib]
  rw [← integral_finsetSum _ (fun j _ => J j),(h.left_vector a).ibp p.toShortTest,neg_neg]
  simp only [h.left_div a]

theorem adj_growth : Growth (adjoint γ f W) :=
  (growth_sum univ (h := fun i v => ∑ j, aBar γ f v i j * dx i (dx j W) v)
    (fun i _ => growth_sum univ (h := fun j v => aBar γ f v i j * dx i (dx j W) v)
      (fun j _ => (h.ga i j).mul (a.g₂ i j)))).add
    ((growth_const 2).mul (growth_sum univ (h := fun i x => bBar γ f x i * dx i W x)
      (fun i _ => (h.gb i).mul (a.g₁ i))))

theorem test_integral :
    (∫ v, landau γ f v * W v) = ∫ v, f v * adjoint γ f W v := by
  have b (v : Velocity) : landau γ f v * W v =
      W v * contract (aBar γ f v) (second f v) - W v * cBar γ f v * f v := by
    rw [h.nondiv,show second f v = hess f v from funext fun i => funext fun j => dx_dx i j v h.smooth]
    ring
  have I : Integrable (fun v => W v * contract (aBar γ f v) (second f v)) :=
    (a.g.mul_rapid (rapid_sum univ (h := fun i v => ∑ j, aBar γ f v i j * dx i (dx j f) v)
      (fun i _ => rapid_sum univ (h := fun j v => aBar γ f v i j * dx i (dx j f) v)
        (fun j _ => (h.ga i j).mul_rapid (h.rap_dxdx i j))))).integrable
  have J := ((a.g.mul h.gc).mul_rapid h.rap).integrable
  simp only [b]
  rw [integral_sub I J,h.twice_ibp a h.rapidTest]
  simp only [add_mul]
  rw [integral_add ((h.adj_growth a).mul_rapid h.rap).integrable J,add_sub_cancel_right]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end Spatial
end KacLandau
end
