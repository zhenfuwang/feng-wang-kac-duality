import KacLandau.ParabolicUniform

/-!
# From L² convergence to total variation

Only the tails of the limiting solution need to be controlled. Its mass
on a radial cutoff agrees with the initial mass on the same cutoff.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Parabolic
open Barrier Barrier.Entropy.Root.Uniqueness

private theorem scalar {a b f η : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (u : 0 ≤ f) (v : f ≤ 1)
    (e : 0 < η) :
    |a-b| ≤ a-b + 2 * (η*f + (a-b)^2 / η + (b-b*f)) := by
  have w : 0 ≤ (a-b)^2 / η := div_nonneg (sq_nonneg _) e.le
  have y := mul_le_of_le_one_right q v
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_nonneg e.le u]
  have z : b-a ≤ η + (a-b)^2 / η := by
    rw [← sub_le_iff_le_add',le_div_iff₀ e]
    nlinarith [sq_nonneg (a-b+η)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [mul_le_mul_of_nonneg_right z u,mul_le_of_le_one_right p v,
    mul_le_of_le_one_right w v]

variable {n : ℕ} {γ T : ℝ} {P Q : PDF (Config n)}

theorem distance_bound (p : MemLp P.val 2) (q : MemLp Q.val 2) (k : ℕ) {η : ℝ} (e : 0 < η) :
    lOne (P.val - Q.val) ≤ 2 * (η*(∫ x : Config n, shellCut k x) + delta P Q / η +
      (1 - ∫ x, shellCut k x ∂Q.prob)) := by
  have i : Integrable (shellCut k : Config n → ℝ) :=
    (shellCut_smooth k).continuous.integrable_of_hasCompactSupport (shellCut_support k)
  have j := Q.expect_int.mp ((shellCut_smooth k).continuous.integrable_of_hasCompactSupport
    (μ := Q.prob) (shellCut_support k))
  have r := (p.sub q).integrable_sq
  have b := ((i.const_mul η).add (r.div_const η)).add (Q.int.sub j)
  refine (integral_mono (P.int.sub Q.int).abs
    ((P.int.sub Q.int).add (b.const_mul 2)) (fun x => scalar (P.nonneg x) (Q.nonneg x)
      (shellCut_nn _ _) (shellCut_le _ _) e)).trans_eq ?_
  rw [integral_add' (P.int.sub Q.int) (b.const_mul 2),integral_const_mul,
    integral_sub' P.int Q.int,P.mass,Q.mass,sub_self,zero_add,
    integral_add' ((i.const_mul η).add (r.div_const η)) (Q.int.sub j),
    integral_add' (i.const_mul η) (r.div_const η),integral_const_mul,integral_div,
    integral_sub' Q.int j,Q.mass,Q.expect]
  rfl

variable {F : ℝ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem uniform_distance (g : IntegratedWeak (landauMaster γ n) T P G)
    (p : ∀ t ≥ 0, MemLp (G t).val 2)
    (q : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, MemLp (F ε t).val 2)
    (w : TendstoUniformlyOn (fun ε t => delta (F ε t) (G t)) (fun _ => 0)
      (𝓝[>] 0) (Icc 0 T)) :
    TendstoUniformlyOn (fun ε t => lOne ((F ε t).val - (G t).val)) (fun _ => 0)
      (𝓝[>] 0) (Icc 0 T) := by
  have y : Tendsto (fun k => ∫ x, shellCut k x ∂P.prob) atTop (𝓝 1) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := P.prob) (fun _ => (1:ℝ))
      (F := fun k => shellCut k) (f := fun _ => (1:ℝ))
      (fun k => (shellCut_smooth k).continuous.aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => by simpa using shell_abs k x)
      (ae_of_all _ shell_limit)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ d
  obtain ⟨k,b⟩ := (y.eventually (lt_mem_nhds (show 1-δ/8 < 1 by linarith))).exists
  let A := ∫ x : Config n, shellCut k x
  have a : 0 ≤ A := integral_nonneg (shellCut_nn _)
  let η := δ / (8 * (A+1))
  have h : 0 < η := by unfold η; positivity
  have z : η * (A+1) = δ/8 := by unfold η; field_simp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp w (δ/8 * η) (by positivity),
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε v r
  intro t ht
  have e := g.invariant_test ht (shellCut_smooth k) (fun l s x => shellCut_hit k l x s)
    (shell_abs k)
  have u := v t ht
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (delta_nn _ _),← div_lt_iff₀ h] at u
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (lOne_nn _)]
  refine (distance_bound (q ε r t ht.1) (p t ht.1) k h).trans_lt ?_
  rw [e]
  change 2 * (η*A + _ + _) < δ
  linarith

end KacLandau.Parabolic
end
