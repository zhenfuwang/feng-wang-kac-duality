import KacLandau.ParabolicSpaceDual

/-! # A uniform pointwise expansion on the initial spatial neighborhood -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {W : ℕ → ℝ → Space (Config n)} {t M : ℝ} {F : ℝ → PDF (Config n)}
    {D : (Config n → ℝ) → Config n → ℝ}

variable {P : PDF (Config n)} {S : Scheme (Config n)} {s : Scheme.Start P M}
    {r : S.Reversible} {x : Config n}

theorem local_difference (b : ∀ x, P x ≤ M) (d : CoreTest θ) (c : ∀ x, θ x ∈ Icc 0 1)
    (Q : PDF (Config n)) :
    |(∫ x, P x ∂Q.prob) - (∫ x, θ x * P x ∂Q.prob)| ≤
      M * |1 - (∫ x, θ x ∂Q.prob)| := by
  have i : Integrable P.val Q.prob := (integrable_const M).mono'
    P.meas.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (P.nonneg _)).le.trans (b x))
  have j : Integrable θ Q.prob :=
    d.smooth.continuous.integrable_of_hasCompactSupport d.compact
  have k : Integrable (fun x => θ x * P x) Q.prob :=
    i.bdd_mul d.smooth.continuous.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (c x).1).le.trans (c x).2)
  have a : 0 ≤ M := (P.nonneg 0).trans (b 0)
  rw [← integral_sub i k]
  refine abs_integral_le_integral_abs.trans ?_
  have l : Integrable (fun x => 1 - θ x) Q.prob := (integrable_const _).sub j
  refine (integral_mono (i.sub k).abs (l.const_mul M) ?_).trans ?_
  · intro x
    change |P x - θ x * P x| ≤ M * (1 - θ x)
    rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (c x).2),
      abs_of_nonneg (P.nonneg x),mul_comm]
    exact mul_le_mul_of_nonneg_right (b x) (sub_nonneg.mpr (c x).2)
  rw [integral_const_mul,integral_sub (integrable_const _) j,integral_const,
    probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) a

theorem short_time (c : SmoothRate γ ε χ n)
    (b : ∀ x, P x ≤ M) (dp : ContDiff ℝ ∞ P.val) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Config n → ℝ, Continuous u →
      Reverse (regularized γ ε χ n) P t u →
      ∀ x, shellCut m =ᶠ[𝓝 x] (fun _ : Config n => 1) →
      |u x - polynomial (regularized γ ε χ n) (fun y => shellCut m y * P y) (k+1) t x| ≤
        C * t^(k+1) := by
  let L := regularized γ ε χ n
  let g (y) := shellCut m y * P y
  have q : CoreTest g := ⟨(shell_test _ _).smooth.mul dp,(shellCut_support _).mul_right⟩
  have j := shell_test n m
  have e := smooth_core c
  obtain ⟨A,pa,ha⟩ := poly_law q e (k+1)
  obtain ⟨B,pb,hb⟩ := poly_law j e (k+1)
  have a : 0 ≤ M := (P.nonneg 0).trans (b 0)
  refine ⟨M * B + A,by positivity,fun t ht f df r x hx => ?_⟩
  have ct (v) (d : CoreTest v) : Continuous (polynomial L v (k+1) t) :=
    (poly_cont d e _).comp (continuous_const.prodMk continuous_id)
  let I (φ : Config n → ℝ) (j : ℕ) := ∫ y, φ y ∂(probe x j).prob
  have estimate (l : ℕ) : |I f l - I (polynomial L g (k+1) t) l| ≤
      M * (|1 - I (polynomial L (shellCut m) (k+1) t) l| + B * t^(k+1)) + A * t^(k+1) := by
    obtain ⟨U,y,z⟩ := r x l
    unfold I
    rw [z]
    have h := local_difference b j (fun x => ⟨shellCut_nn _ _,shellCut_le _ _⟩) (U t)
    have p := hb y t ht
    rw [abs_sub_comm] at p
    exact (abs_sub_le _ (∫ x, g x ∂(U t).prob) _).trans
      (add_le_add (h.trans (mul_le_mul_of_nonneg_left
        ((abs_sub_le _ (∫ x, polynomial L (shellCut m) (k+1) t x ∂(probe x l).prob) _).trans
          (add_le_add le_rfl p)) a)) (ha y t ht))
  have l := le_of_tendsto_of_tendsto'
    ((probe_limit x df).sub (probe_limit x (ct _ q))).abs
    (((((probe_limit x (ct _ j)).const_sub 1).abs.add_const
      (B * t^(k+1))).const_mul M).add_const (A * t^(k+1))) estimate
  rw [poly_one _ _ _ hx,sub_self,abs_zero,zero_add] at l
  rw [add_mul,mul_assoc]
  exact l

end KacLandau.Parabolic.Interior
end
