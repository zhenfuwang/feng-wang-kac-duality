import KacLandau.ParabolicCompact
import KacLandau.ParabolicTime

/-! # Continuity of the heat generator down to the initial time

Only the density itself needs a global integrability bound. Near each
point we take a compactly supported extension of the initial data.
Outside this patch the differentiated kernel tends uniformly to zero.
-/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}


def decay (n : ℕ) (d : ℝ) := major n d * exp (-(1 / (4*d)))

theorem decay_zero (n : ℕ) : decay n 0 = 0 := by simp [decay,major]

theorem decay_cont (n : ℕ) : ContinuousWithinAt (decay n) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,decay_zero]
  exact off_diagonal n

theorem lap_congr {x : Config n} (h : f =ᶠ[𝓝 x] g) : laplacian f x = laplacian g x := by
  rw [laplacian,laplacian,(h.fderiv (𝕜 := ℝ)).fderiv_eq]

theorem local_estimate {x y : Config n} (hf : Integrable f) (hg : Integrable g)
    (eq : ∀ z, ‖x-z‖ ≤ 2 → f z = g z)
    (hy : ‖x-y‖ < 1) (p : 0 ≤ d) :
    |laplacian (heat d f) y - laplacian (heat d g) y| ≤
      lOne (f-g) * decay n d := by
  rcases p.eq_or_lt with u|p
  · subst d
    have e : f =ᶠ[𝓝 y] g :=
      ((continuous_const.sub continuous_id).norm.continuousAt.eventually
        (gt_mem_nhds (show ‖x-y‖ < 2 by linarith))).mono fun _ h => eq _ h.le
    rw [show heat 0 f = f from funext (heat_zero f),show heat 0 g = g from funext (heat_zero g),
      lap_congr e,sub_self,abs_zero,decay_zero,mul_zero]
  rw [lap_repr p hf,lap_repr p hg,← integral_sub (lap_int p hf y) (lap_int p hg y),
    lOne,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((lap_int p hf y).sub (lap_int p hg y)).abs (((hf.sub hg).abs).mul_const _) ?_)
  intro z
  dsimp only [Pi.sub_apply]
  rw [← sub_mul,abs_mul]
  by_cases h : ‖x-z‖ ≤ 2
  · simp [eq z h]
  have b : 1 ≤ ‖y-z‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub x y z]
  have a : 1 ≤ energy (y-z) := by
    nlinarith [norm_sq_le_energy (y-z)]
  refine mul_le_mul_of_nonneg_left ((lap_major p _).trans ?_) (abs_nonneg _)
  unfold decay
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right a (by positivity)))) (major_pos _ p).le

theorem lap_zero_cont (h : ContDiff ℝ 2 f) (i : Integrable f) (x : Config n) :
    ContinuousWithinAt (fun y : ℝ × Config n => laplacian (heat y.1 f) y.2)
      (Ici 0 ×ˢ univ) (0,x) := by
  obtain ⟨g,c,k,eq⟩ := localize h x
  have j : Integrable g := c.continuous.integrable_of_hasCompactSupport k
  obtain ⟨A,b⟩ := (laplacian_compact k).exists_bound_of_continuous (laplacian_cont c)
  have a := (heat_cont (laplacian_cont c)
    (fun y => show |laplacian g y| ≤ A by simpa using b y)).continuousAt (x := (0,x))
  let L := 𝓝[Ici 0 ×ˢ univ] ((0:ℝ),x)
  have y : Tendsto (fun u : ℝ × Config n => decay n u.1) L (𝓝 0) := by
    have v : Tendsto (fun u : ℝ × Config n => u.1) L (𝓝[≥] 0) :=
      continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hu => hu.1)
    simpa only [decay_zero,Function.comp_def] using (decay_cont n).tendsto.comp v
  have z : Tendsto (fun u : ℝ × Config n =>
      laplacian (heat u.1 f) u.2 - heat u.1 (laplacian g) u.2) L (𝓝 0) := by
    have v := y.const_mul (lOne (f-g))
    rw [mul_zero] at v
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
    have w : ∀ᶠ u in L, ‖x-u.2‖ < 1 :=
      ((continuous_const.sub continuous_snd).norm.tendsto ((0:ℝ),x)).mono_left
        nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by simp))
    filter_upwards [w,self_mem_nhdsWithin] with u hu a'
    rw [norm_eq_abs,← lap_local _ a'.1 c k]
    exact local_estimate i j eq hu a'.1
  have e : f =ᶠ[𝓝 x] g := ((continuous_const.sub continuous_id).norm.tendsto x
    |>.eventually (gt_mem_nhds (show ‖x-x‖ < 2 by simp))).mono fun _ u => eq _ u.le
  rw [ContinuousWithinAt]
  simpa only [sub_add_cancel,zero_add,show heat 0 f = f from funext (heat_zero f),
    heat_zero,lap_congr e] using z.add (a.tendsto.mono_left nhdsWithin_le_nhds)

theorem lap_cont (h : ContDiff ℝ 2 f) (i : Integrable f) :
    ContinuousOn (fun y : ℝ × Config n => laplacian (heat y.1 f) y.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨d,x⟩ hd
  rcases (show 0 ≤ d from hd.1).eq_or_lt with e|e
  · subst d; exact lap_zero_cont h i x
  exact (lap_pos_cont i _ e).continuousWithinAt

end KacLandau.Barrier.Heat
end
