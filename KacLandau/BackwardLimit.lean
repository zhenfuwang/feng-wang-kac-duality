import KacLandau.Schedule
import KacLandau.WeakLimit
import Mathlib.Logic.Equiv.Fintype

/-!
# Weak limits of symmetric backward collision tests

The limit is taken in L² of a specified product law. Averaging over the
permutation group gives a representative symmetric on every configuration.
The squared error is bounded by propagating the squared terminal error.
This last assertion uses the Markov property before passage to the limit.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace KacLandau

/-- The squared error from a constant, still a test with values in [0,1]. -/
def sqTest {X : Type*} [MeasurableSpace X] (w : Test X) (c : ℝ)
    (hc : c ∈ Icc (0:ℝ) 1) : Test X where
  val x := (w x - c)^2
  meas := (w.meas.sub measurable_const).pow_const 2
  bound x := by
    have p : |w x - c| ≤ 1 := abs_le.mpr
      ⟨by linarith [w.nonneg x,hc.2],by linarith [w.le_one x,hc.1]⟩
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (abs_nonneg _) p 2⟩

namespace Mix

variable {I X : Type*} [Fintype I] [MeasureSpace X] (A : Mix I X)

/-- The mass left at the current state is nonnegative. -/
theorem apply_nonneg {f : X → ℝ} (h : ∀ y, 0 ≤ f y) (x : X) : 0 ≤ A.apply f x := by
  have a (i : I) : -(2 * (A.edges i).rate x * f x) ≤ (A.edges i).delta f x := by
    have b := mul_nonneg ((A.edges i).bound x).1
      (add_nonneg (h ((A.edges i).go x)) (h ((A.edges i).back x)))
    unfold Jump.delta
    linarith
  have u := Finset.sum_le_sum (s := Finset.univ) fun i _ => a i
  rw [Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.mul_sum] at u
  unfold apply
  linarith [mul_le_mul_of_nonneg_right (A.bound x) (h x)]

theorem apply_affine (g f : X → ℝ) (a b : ℝ) (x : X) :
    A.apply (fun y => g y - a * f y - b) x = A.apply g x - a * A.apply f x - b := by
  have h (i : I) : (A.edges i).delta (fun y => g y - a * f y - b) x =
      (A.edges i).delta g x - a * (A.edges i).delta f x := by
    unfold Jump.delta
    ring
  simp only [apply,h,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

/-- Jensen's inequality from the affine support of the square at the mean. -/
theorem move_square {w v : Test X} {c : ℝ} (h : ∀ y, (w y - c)^2 ≤ v y) (x : X) :
    (A.move w x - c)^2 ≤ A.move v x := by
  let z := A.apply w.val x
  have p (y) : 0 ≤ v y - 2 * (z-c) * w y - (c^2-z^2) := by
    nlinarith only [h y,sq_nonneg (w y - z)]
  have k := A.apply_nonneg p x
  rw [A.apply_affine] at k
  change 0 ≤ A.apply v.val x - 2 * (z-c) * z - (c^2-z^2) at k
  change (z-c)^2 ≤ A.apply v.val x
  nlinarith only [k]

end Mix

theorem collision_square {n : ℕ} (γ t : ℝ) (w : Test (Config n)) (c : ℝ)
    (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) (x : Config n) :
    ((collisions γ n).atTime m t w x - c)^2 ≤
      (collisions γ n).atTime m t (sqTest w c hc) x := by
  suffices ∀ k : ℕ, ∀ y : Config n, ((collisions γ n).atStep m k w y - c)^2 ≤
      (collisions γ n).atStep m k (sqTest w c hc) y from this _ x
  intro k
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    intro y
    simp only [Scheme.atStep,Function.iterate_succ_apply']
    exact (batch γ m n).move_square ih y

namespace BackwardLimit

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem mem_two (w : Test X) : MemLp w.val 2 ν :=
  MemLp.of_bound w.meas.aestronglyMeasurable 1 (ae_of_all _ w.norm_le)

omit [IsProbabilityMeasure ν] in
private theorem inner_integral {a b : X → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ⟪ha.toLp a,hb.toLp b⟫ = ∫ x, a x * b x ∂ν := by
  rw [L2.inner_def]
  exact integral_congr_ae ((ha.coeFn_toLp.and hb.coeFn_toLp).mono fun x h => by
    simp only [Real.inner_apply,h.1,h.2])

private theorem weak_l2 (w : ℕ → Test X) :
    ∃ f : X → ℝ, Measurable f ∧ MemLp f 2 ν ∧ ∀ g : X → ℝ, MemLp g 2 ν →
      Tendsto (fun m => ∫ x, w m x * g x ∂ν) subnet (𝓝 (∫ x, f x * g x ∂ν)) := by
  let W (m : ℕ) := (mem_two ν (w m)).toLp (w m).val
  have b (m) : ‖W m‖ ≤ √1 := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,inner_integral]
    have h (x) : w m x * w m x ≤ 1 :=
      (mul_le_of_le_one_right ((w m).nonneg x) ((w m).le_one x)).trans ((w m).le_one x)
    simpa using integral_mono ((mem_two ν (w m)).integrable_mul (mem_two ν (w m)))
      (integrable_const (1:ℝ)) h
  obtain ⟨f,hf⟩ := hilbert_subnet b
  refine ⟨f,(Lp.stronglyMeasurable f).measurable,Lp.memLp f,fun g hg => ?_⟩
  have l := hf (hg.toLp g)
  have e : ⟪f,hg.toLp g⟫ = ∫ x, f x * g x ∂ν := by
    rw [L2.inner_def]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp only [Real.inner_apply,hx])
  rw [e] at l
  exact l.congr fun m => inner_integral ν (mem_two ν (w m)) hg

private theorem clip_sign {x y : ℝ} (hy : y ∈ Icc 0 1) :
    (y - min 1 (max 0 x)) * (x - min 1 (max 0 x)) ≤ 0 := by
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,min_eq_right zero_le_one,sub_zero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy.1 hx
  rw [max_eq_right hx]
  rcases le_total x 1 with t|t
  · simp [min_eq_right t]
  rw [min_eq_left t]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr t)

/-- Test against the distance from the closed interval to recover the
pointwise range restriction for a representative of the weak limit. -/
theorem weak_test (w : ℕ → Test X) :
    ∃ v : Test X, ∀ g : X → ℝ, MemLp g 2 ν →
      Tendsto (fun m => ∫ x, w m x * g x ∂ν) subnet (𝓝 (∫ x, v x * g x ∂ν)) := by
  obtain ⟨f,m,i,l⟩ := weak_l2 ν w
  let v : Test X := ⟨fun x => min 1 (max 0 (f x)),
    measurable_const.min (measurable_const.max m),
    fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩⟩
  have k := mem_two ν v
  have u := i.sub k
  have d : ∫ x, (f x - v x)^2 ∂ν ≤ 0 := by
    have z := (l _ u).sub_const (∫ x, v x * (f-v.val) x ∂ν)
    erw [← integral_sub' (i.integrable_mul u) (k.integrable_mul u)] at z
    have e : (fun x => (f x - v x)^2) = f * (f-v.val) - v.val * (f-v.val) := by
      funext x
      simp only [Pi.sub_apply,Pi.mul_apply]
      ring
    rw [e]
    apply le_of_tendsto' z
    intro n
    erw [← integral_sub ((mem_two ν (w n)).integrable_mul u) (k.integrable_mul u)]
    refine integral_nonpos_of_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply,Pi.mul_apply,← sub_mul]
    exact clip_sign (x := f x) ((w n).bound x)
  have e := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x - v x))
    ((memLp_two_iff_integrable_sq u.1).mp u)).mp (le_antisymm d
      (integral_nonneg fun x => sq_nonneg _))
  have eq : f =ᵐ[ν] v.val := e.mono fun x hx => sub_eq_zero.mp
    (sq_eq_zero_iff.mp (show (f x - v x)^2 = 0 from hx))
  refine ⟨v,fun g hg => ?_⟩
  rw [← integral_congr_ae (show (fun x => f x * g x) =ᵐ[ν] fun x => v x * g x from
    eq.mono fun x hx => congrArg (· * g x) hx)]
  exact l g hg

/-- A lower semicontinuity inequality obtained with one L² test. -/
theorem square_limit {w v : ℕ → Test X} {Φ : Test X} {c D : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (h : ∀ m x, (w m x - c)^2 ≤ v m x)
    (l : ∀ g : X → ℝ, MemLp g 2 ν →
      Tendsto (fun m => ∫ x, w m x * g x ∂ν) subnet (𝓝 (∫ x, Φ x * g x ∂ν)))
    (d : Tendsto (fun m => ∫ x, v m x ∂ν) subnet (𝓝 D)) :
    (∫ x, (Φ x - c)^2 ∂ν) ≤ D := by
  let g := fun x => Φ x - c
  have i : MemLp g 2 ν := (mem_two ν Φ).sub (memLp_const c)
  have j := (mem_two ν Φ).integrable_mul i
  have a := (((l g i).sub_const (∫ x, Φ x * g x ∂ν)).const_mul 2).const_add
    (∫ x, (Φ x - c)^2 ∂ν)
  rw [sub_self,mul_zero,add_zero] at a
  refine le_of_tendsto_of_tendsto' a d fun m => ?_
  have k := (mem_two ν (w m)).integrable_mul i
  have b : Integrable (fun x => (Φ x - c)^2) ν := (sqTest Φ c hc).integrable ν
  erw [← integral_sub k j,← integral_const_mul,← integral_add b ((k.sub' j).const_mul 2)]
  refine integral_mono (b.add ((k.sub' j).const_mul 2)) ((v m).integrable ν) fun x => ?_
  simp only [Pi.mul_apply,g]
  nlinarith only [h m x,sq_nonneg (w m x - Φ x)]

variable {n : ℕ}

def average (v : Test (Config n)) : Test (Config n) where
  val x := (Fintype.card (Perm n) : ℝ)⁻¹ * ∑ σ : Perm n, v (x ∘ σ)
  meas := measurable_const.mul (Finset.measurable_fun_sum _ fun σ _ =>
    v.meas.comp (reindex_meas σ))
  bound x := by
    have h : 0 < (Fintype.card (Perm n) : ℝ) := by exact_mod_cast Fintype.card_pos
    refine ⟨mul_nonneg (inv_nonneg.mpr h.le)
      (Finset.sum_nonneg fun σ _ => v.nonneg _),?_⟩
    rw [inv_mul_le_iff₀ h,mul_one]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (σ : Perm n) _ => v.le_one (x ∘ σ))

theorem average_symm (v : Test (Config n)) (σ : Perm n) (x : Config n) :
    average v (x ∘ σ) = average v x := by
  unfold average
  refine congrArg (fun r : ℝ => (Fintype.card (Perm n) : ℝ)⁻¹ * r) ?_
  exact Fintype.sum_equiv (Equiv.mulLeft σ) (fun τ => v ((x ∘ σ) ∘ τ))
    (fun τ => v (x ∘ τ)) (fun _ => rfl)

/-- A permutation-invariant sequence has a pointwise symmetric weak limit.
We average over permutations only after taking the Hilbert-space limit. -/
theorem symmetric_limit (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (w : ℕ → Test (Config n)) (sym : ∀ m (σ : Perm n) x, w m (x ∘ σ) = w m x) :
    ∃ Φ : Test (Config n), (∀ (σ : Perm n) x, Φ (x ∘ σ) = Φ x) ∧
      ∀ g : Config n → ℝ, MemLp g 2 (law n μ) →
        Tendsto (fun m => ∫ x, w m x * g x ∂law n μ) subnet (𝓝 (∫ x, Φ x * g x ∂law n μ)) := by
  obtain ⟨v,l⟩ := weak_test (law n μ) w
  refine ⟨average v,average_symm v,fun g hg => ?_⟩
  have i (σ : Perm n) : Integrable (fun x => v (x ∘ σ) * g x) (law n μ) :=
    (mem_two _ (v.comp (reindex_meas σ))).integrable_mul hg
  have e (σ : Perm n) : (∫ x, v (x ∘ σ) * g x ∂law n μ) = ∫ x, v x * g x ∂law n μ := by
    let f := fun x : Config n => g (x ∘ σ.symm)
    have j : MemLp f 2 (law n μ) := hg.comp_measurePreserving (mp_block μ σ.symm.injective)
    have a (u : Test (Config n)) :
        (∫ x, u (x ∘ σ) * g x ∂law n μ) = ∫ x, u x * f x ∂law n μ := by
      have b (x : Config n) : f (x ∘ σ) = g x := by
        unfold f
        exact congrArg g (funext fun r => by simp)
      simpa only [Pi.mul_apply,b] using
        mp_int (mp_block μ σ.injective) ((mem_two _ u).integrable_mul j)
    rw [a v]
    refine tendsto_nhds_unique (l f j) ((l g hg).congr fun m => ?_)
    simpa only [sym] using a (w m)
  have h : 0 < (Fintype.card (Perm n) : ℝ) := by exact_mod_cast Fintype.card_pos
  change Tendsto _ _ (𝓝 (∫ x, ((Fintype.card (Perm n) : ℝ)⁻¹ *
    ∑ σ : Perm n, v (x ∘ σ)) * g x ∂law n μ))
  simp only [mul_assoc,Finset.sum_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun σ _ => i σ),
    e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ h.ne']
  exact l g hg

end BackwardLimit

/-- Symmetric backward representative and mean-square bound for each
product law. The same subnet works for every L² pairing and every shift. -/
theorem backward_limit {n : ℕ} (γ t : ℝ) (w : Test (Config n))
    (hw : ∀ σ : Perm n, ∀ x, w (x ∘ σ) = w x)
    (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    ∃ Φ : Test (Config n), (∀ σ : Perm n, ∀ x, Φ (x ∘ σ) = Φ x) ∧
      (∀ g : Config n → ℝ, MemLp g 2 (law n μ) →
        Tendsto (fun m => ∫ x, (collisions γ n).atTime m t w x * g x ∂law n μ)
          subnet (𝓝 (∫ x, Φ x * g x ∂law n μ))) ∧
      (∀ c : ℝ, ∀ hc : c ∈ Icc (0:ℝ) 1, ∀ D : ℝ,
        Tendsto (fun m => ∫ x, (collisions γ n).atTime m t (sqTest w c hc) x ∂law n μ)
          subnet (𝓝 D) → (∫ x, (Φ x - c)^2 ∂law n μ) ≤ D) := by
  let W := fun m => (collisions γ n).atTime m t w
  have sym (m) (σ : Perm n) (x) : W m (x ∘ σ) = W m x := by
    have a : w.comp (reindex_meas σ) = w := Test.ext (hw σ)
    have h := (collision_equivariant γ n).walk σ m ((collisions γ n).count m t) w
    rw [a] at h
    exact congrArg (fun v : Test (Config n) => v x) h.symm
  obtain ⟨Φ,s,l⟩ := BackwardLimit.symmetric_limit μ W sym
  refine ⟨Φ,s,l,fun c hc D d => ?_⟩
  exact BackwardLimit.square_limit (law n μ) (w := W)
    (v := fun m => (collisions γ n).atTime m t (sqTest w c hc))
    hc (collision_square γ t w c hc) l d

end KacLandau
end
