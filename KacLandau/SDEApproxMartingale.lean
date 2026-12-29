import KacLandau.SDEApproxMoments

/-!
# The martingale identity for limiting correlations

For each history test ending at s we form the limiting weighted
expectations at times t ≥ s. They satisfy the integrated martingale
identity with the exact Cartesian Itô generator, including at γ = -3.

These are limits of correlations on a common subnet. This result does
not assume or assert a path-space representation of the limiting
correlations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {γ M s t ε : ℝ} {φ : Config n → ℝ}
  {w : ℕ → Test (Sample n)}

def correlation (P : PDF Velocity) (γ : ℝ) (w : ℕ → Test (Sample n))
    (φ : Config n → ℝ) (t : ℝ) :=
  limUnder subnet (fun m => ∫ r, φ (process γ m t r) * w m (driven r) ∂space n P)

def offset (n m : ℕ) (s t : ℝ) := (schedule n).count m t - (schedule n).count m s

theorem count_mono (n m : ℕ) (h : s ≤ t) :
    (schedule n).count m s ≤ (schedule n).count m t :=
  Nat.floor_mono (div_le_div_of_nonneg_right h ((schedule n).pos m).le)

theorem offset_limit (n : ℕ) (p : 0 ≤ s) (l : s ≤ t) :
    Tendsto (fun m => (schedule n).time m (offset n m s t)) subnet (𝓝 (t-s)) := by
  refine (((schedule n).time_lim (p.trans l)).sub ((schedule n).time_lim p)).congr fun m => ?_
  rw [offset,Grid.time,Grid.time,Grid.time,Nat.cast_sub (count_mono n m l),sub_mul]

theorem moment_eq (γ : ℝ) (h : s ≤ t) (m : ℕ) :
    moment P γ s w m (offset n m s t) φ =
      ∫ r, φ (process γ m t r) * w m (driven r) ∂space n P := by
  rw [moment,offset,Nat.add_sub_of_le (count_mono n m h)]
  rfl

theorem correlation_limit (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (i : Integrable φ)
    (w : ℕ → Test (Sample n)) (t : ℝ) :
    Tendsto (fun m => ∫ r, φ (process γ m t r) * w m (driven r) ∂space n P)
      subnet (𝓝 (correlation P γ w φ t)) := by
  apply bounded_subnet (C := M * lOne φ)
  intro m
  rw [← moment_eq γ (le_refl t)]
  exact moment_bound a γ t w m _ i

theorem moment_limit (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (i : Integrable φ)
    (w : ℕ → Test (Sample n)) (l : s ≤ t) :
    Tendsto (fun m => moment P γ s w m (offset n m s t) φ)
      subnet (𝓝 (correlation P γ w φ t)) :=
  (correlation_limit a γ i w t).congr fun m => (moment_eq γ l m).symm

theorem time_difference {u : ℝ} (n : ℕ) (p : 0 ≤ s) (l : s ≤ u) (r : s ≤ t) :
    Tendsto (fun m => (schedule n).time m (offset n m s u) -
      (schedule n).time m (offset n m s t)) subnet (𝓝 (u-t)) := by
  simpa using (offset_limit n p l).sub (offset_limit n p r)

theorem correlation_cont (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (p : 0 ≤ s) (i : Integrable φ) :
    ContinuousOn (correlation P γ w φ) (Ici s) := by
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,hc⟩ := moment_modulus a lo hi h i (half_pos he)
  have l : Tendsto (fun u => ε / 2 + C * |u - t|) (𝓝[Ici s] t) (𝓝 (ε / 2)) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ici s) (a := t))).sub_const
      t).abs.const_mul C |>.const_add (ε / 2)
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (half_lt_self he))] with u hu b
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ b
  exact le_of_tendsto_of_tendsto
    ((moment_limit a γ i w hu).sub (moment_limit a γ i w ht)).abs
    (((time_difference n p hu ht).abs.const_mul C).const_add (ε/2))
    ((hc.filter_mono subnet_le).mono fun _ hm => hm _ _)

theorem correlation_taylor (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (p : 0 ≤ s) (d : ContDiff ℝ 2 φ) (b : HasCompactSupport φ) (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u t : ℝ, s ≤ u → s ≤ t →
      |correlation P γ w φ u - correlation P γ w φ t -
        (u-t) * correlation P γ w (generator γ n φ) t| ≤
          |u-t| * (2*ε + C * |u-t|) := by
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport b
  have j := generator_int lo hi d b
  obtain ⟨C,c,k⟩ := moment_modulus a lo hi h j e
  refine ⟨C,c,fun u t hu ht => ?_⟩
  have l := time_difference n p hu ht
  refine le_of_tendsto_of_tendsto (((moment_limit a γ i w hu).sub
    (moment_limit a γ i w ht)).sub (l.mul (moment_limit a γ j w ht))).abs
    (l.abs.mul ((l.abs.const_mul C).const_add (2*ε))) ?_
  filter_upwards [k.filter_mono subnet_le,
    (moment_jump a lo hi h d b e).filter_mono subnet_le] with m cm jm
  exact (schedule n).linearize m (F := fun k => moment P γ s w m k φ)
    (G := fun k => moment P γ s w m k (generator γ n φ)) c jm cm _ _

theorem correlation_deriv (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (h : Past s w) (p : 0 ≤ s) (d : ContDiff ℝ 2 φ) (b : HasCompactSupport φ) (ht : s < t) :
    HasDerivAt (correlation P γ w φ) (correlation P γ w (generator γ n φ) t) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,hc⟩ := correlation_taylor a lo hi h p d b (show 0 < ε/4 by positivity)
  have l : Tendsto (fun u => C * |u-t|) (𝓝[≠] t) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 t)).sub_const t).abs.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := {t}ᶜ))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),
    l.eventually (gt_mem_nhds (half_pos he))] with u hu y z
  have q := abs_pos.mpr (sub_ne_zero.mpr (show u ≠ t from hu))
  rw [Real.dist_eq,slope_def_field,div_sub' (sub_ne_zero.mpr (show u ≠ t from hu)),abs_div]
  refine (div_lt_iff₀ q).mpr ?_
  refine (hc u t (le_of_lt y) ht.le).trans_lt ?_
  rw [mul_comm ε]
  exact mul_lt_mul_of_pos_left (by linarith) q

/-- Martingale problem at the level of limiting weighted expectations. -/
theorem correlation_martingale (cap : 0 < M) (bound : ∀ᵐ x, P x ≤ M)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (h : Past s w) (p : 0 ≤ s) (l : s ≤ t)
    (d : ContDiff ℝ 2 φ) (b : HasCompactSupport φ) :
    correlation P γ w φ t - correlation P γ w φ s =
      ∫ u in Ioc s t, correlation P γ w (generator γ n φ) u := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (pow_pos cap _) (pdf_tensor_cap bound n)
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport b
  have c := (correlation_cont a lo hi h p i).mono (show Icc s t ⊆ Ici s from Icc_subset_Ici_self)
  have k := (correlation_cont a lo hi h p (generator_int lo hi d b)).mono
    (show Icc s t ⊆ Ici s from Icc_subset_Ici_self)
  have y := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l c
    (fun _ hu => correlation_deriv a lo hi h p d b hu.1) (k.intervalIntegrable_of_Icc l)
  rw [intervalIntegral.integral_of_le l] at y
  exact y.symm

end KacLandau.SDE.Approx
end
