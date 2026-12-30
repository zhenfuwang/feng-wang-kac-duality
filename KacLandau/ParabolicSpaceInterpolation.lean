import KacLandau.ParabolicSpaceSlope

/-! # Uniform initial derivatives of an approximated space-time profile -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

abbrev Z (n : ℕ) := ℝ × Config n
abbrev here (x : Config n) := 𝓝[>] (0:ℝ) ×ˢ 𝓝 x

theorem here_lim (x : Config n) :
    Tendsto (fun z => z) (here x) (𝓝 (0,x)) :=
  (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd

theorem here_pos (x : Config n) : ∀ᶠ z in here x, 0 < z.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem here_time (x : Config n) : Tendsto Prod.fst (here x) (𝓝 (0:ℝ)) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem here_small (x : Config n) (a : ℝ) (p : 0 < a) : ∀ᶠ z in here x, z.1 < a :=
  (here_time x).eventually (gt_mem_nhds p)

theorem close_value {x : Config n} {m : ℕ} {C : ℝ}
    (hx : (shellCut m : Config n → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    {f g : Z n → ℝ} {k : ℕ} (h : 0 < k) (c : Continuous g)
    (a : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y : Config n, shellCut m =ᶠ[𝓝 y] (fun _ => 1) →
      |f (t,y) - g (t,y)| ≤ C * t^k) :
    Tendsto f (here x) (𝓝 (g (0,x))) := by
  have j := ((here_time x).pow k).const_mul C
  rw [zero_pow h.ne',mul_zero] at j
  refine (c.continuousAt.tendsto.comp (here_lim x)).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ j
  filter_upwards [here_pos x,here_small x 1 zero_lt_one,tendsto_snd.eventually
    (show ∀ᶠ y in 𝓝 x, shellCut m =ᶠ[𝓝 y] (fun _ => 1) from
      (show ∀ᶠ y in 𝓝 x, shellCut m y = 1 from hx).eventually_nhds)] with z hz sz qz
  rw [dist_comm,Real.dist_eq]
  exact a _ ⟨hz,sz.le⟩ _ qz

theorem slide_deriv {g : Z n → ℝ} (d : ContDiff ℝ 1 g) (z v : Z n) (s : ℝ) :
    HasDerivAt (fun r => g (z+r • v)) (dir v g (z+s • v)) s := by
  have e := ((hasDerivAt_id' s).smul_const v).const_add z
  rw [one_smul] at e
  exact (d.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s e

set_option maxHeartbeats 600000 in
theorem close_derivative {x : Config n} {m : ℕ} {A C : ℝ}
    (hx : (shellCut m : Config n → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    {f g y w : Z n → ℝ} (k : ℕ) (v : Z n) (hv : v.1 ∈ Icc (0:ℝ) 1)
    (ap : 0 ≤ A) (cp : 0 ≤ C) (d : ContDiff ℝ 1 g)
    (e : ∀ z : Z n, ∀ s : ℝ, 0 < (z+s • v).1 →
      HasDerivAt (fun r => f (z+r • v)) (y (z+s • v)) s ∧
      HasDerivAt (fun r => y (z+r • v)) (w (z+s • v)) s)
    (b : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x : Config n, shellCut m x = 1 → |w (t,x)| ≤ A / t^k)
    (a : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x : Config n, shellCut m =ᶠ[𝓝 x] (fun _ => 1) →
      |f (t,x) - g (t,x)| ≤ C * t^(k+2)) :
    Tendsto y (here x) (𝓝 (dir v g (0,x))) := by
  have l : Tendsto (fun p : Z n × ℝ => p.1 + p.2 • v)
      (here x ×ˢ 𝓝 0) (𝓝 (0,x)) := by
    simpa using ((here_lim x).comp tendsto_fst).add
      ((tendsto_snd (f := here x) (g := 𝓝 (0:ℝ))).smul_const v)
  have r := (here_time x).pow (k+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at r
  have j : ∀ᶠ z in here x, ∀ s ∈ Icc 0 (z.1^(k+1)),
      shellCut m =ᶠ[𝓝 (z+s • v).2] (fun _ => 1) :=
    eventually_short r ((continuous_snd.continuousAt.tendsto.comp l).eventually
      (show ∀ᶠ y in 𝓝 x, shellCut m =ᶠ[𝓝 y] (fun _ => 1) from
        (show ∀ᶠ y in 𝓝 x, shellCut m y = 1 from hx).eventually_nhds))
  have dg : Continuous (dir v g) := (d.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dy := dg.continuousAt.tendsto.comp l
  suffices h : Tendsto (fun z : Z n => y (z+(0:ℝ) • v)) (here x) (𝓝 (dir v g (0,x))) by
    simpa using h
  refine secant_limit (here_pos x) (here_time x) k ap
    (show 0 ≤ C * 2^(k+2) by positivity) (f := fun z s => f (z+s • v))
    (g := fun z s => g (z+s • v)) (d := fun z s => dir v g (z+s • v))
    (v := fun z s => y (z+s • v)) (w := fun z s => w (z+s • v)) ?_ dy
  filter_upwards [j,here_pos x,here_small x (1/2) (by norm_num)] with z h p q
  intro s hs
  let u := z+s • v
  have low : z.1 ≤ u.1 := le_add_of_nonneg_right (mul_nonneg hs.1 hv.1)
  have l : s ≤ z.1 := hs.2.trans (pow_le_of_le_one p.le (by linarith) (by omega))
  have high : u.1 ≤ 2*z.1 := by
    change z.1 + s * v.1 ≤ _
    linarith [mul_le_of_le_one_right hs.1 hv.2]
  have hh : u.1 ∈ Ioc (0:ℝ) 1 := ⟨p.trans_le low,by linarith⟩
  obtain ⟨d1,d2⟩ := e z s hh.1
  refine ⟨d1,d2,slide_deriv d z v s,
    (b _ hh _ (h _ hs).eq_of_nhds).trans (div_le_div_of_nonneg_left ap
      (pow_pos p _) (pow_le_pow_left₀ p.le low _)),(a _ hh _ (h _ hs)).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le high _) cp

end KacLandau.Parabolic.Interior
end
