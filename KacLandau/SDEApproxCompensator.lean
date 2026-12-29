import KacLandau.SDEApproxHistory

/-!
# The discrete compensator and its convergence to the Itô drift

All errors are estimated under the actual walk law. The density bound
allows an L¹ estimate against volume even for the Coulomb singularity.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace KacLandau.SDE.Approx

variable {n : ℕ} {P : PDF Velocity} {γ M : ℝ} {φ : Config n → ℝ}

theorem time_ticks (γ : ℝ) (m k : ℕ) :
    process (n := n) γ m ((schedule n).time m k) = ticks γ m k := by
  have e : (schedule n).count m ((schedule n).time m k) = k := by
    rw [Grid.count,Grid.time,mul_div_cancel_right₀ _ ((schedule n).pos m).ne',Nat.floor_natCast]
  unfold process
  rw [e]
  rfl

theorem tick_law (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (m k : ℕ) :
    MeasurePreserving (ticks γ m k) (space n P)
      (a.evolve (collision_reversible γ n) m ((schedule n).time m k)).prob := by
  rw [← time_ticks]
  exact process_law a γ m _

theorem tick_int (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (m k : ℕ)
    (i : Integrable φ) : Integrable (φ ∘ ticks γ m k) (space n P) := by
  obtain ⟨q⟩ := Scheme.Start.exists_of_cap a.pos
    (ae_of_all _ (a.cap (collision_reversible γ n) m ((schedule n).time m k)))
  exact (tick_law a γ m k).integrable_comp_of_integrable (q.expect_int i)

theorem tick_bound (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (m k : ℕ)
    (i : Integrable φ) :
    (∫ r, |φ (ticks γ m k r)| ∂space n P) ≤ M * lOne φ := by
  obtain ⟨q⟩ := Scheme.Start.exists_of_cap a.pos
    (ae_of_all _ (a.cap (collision_reversible γ n) m ((schedule n).time m k)))
  rw [mp_int (tick_law a γ m k) (q.expect_int i.abs), q.expect]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((pair_le i.abs q.test).trans ?_))
    a.pos.le
  simp [lOne]

theorem condition (a : Scheme.Start (P.tensor n) M) (γ : ℝ) (m k : ℕ)
    {w : Test (Sample n)} (h : History k w) (d : Continuous φ) (s : HasCompactSupport φ) :
    (∫ r, φ (ticks γ m (k+1) r) * w (driven r) ∂space n P) =
      ∫ r, (batch γ m n).apply φ (ticks γ m k r) * w (driven r) ∂space n P := by
  have i : Integrable φ := d.integrable_of_hasCompactSupport s
  have b := (w.comp driven_meas).mul (tick_int a γ m (k+1) i)
  have c := (w.comp driven_meas).mul (tick_int a γ m k ((batch γ m n).int i))
  simp only [Function.comp_apply,Test.comp_apply] at b c
  unfold space at *
  rw [integral_prod _ b,integral_prod _ c]
  exact integral_congr_ae (ae_of_all _ fun x => fixed_condition γ m h x d s)

theorem scaled_integrable (γ : ℝ) (m : ℕ) (i : Integrable φ) :
    Integrable (scaled γ m φ) :=
  (((batch γ m n).int i).sub i).smul _

theorem scaled_consistency (lo : -3 ≤ γ) (hi : γ ≤ 1) (d : ContDiff ℝ 2 φ)
    (s : HasCompactSupport φ) :
    Tendsto (fun m => lOne (scaled γ m φ - generator γ n φ)) atTop (𝓝 0) := by
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport s
  have h := domain_of_orbits lo hi i (fun l => compact_orbit l φ d s)
  have eq : generator γ n φ = master γ n φ :=
    (funext (generator_eq_master γ φ)).trans (master_eq γ d).symm
  rw [eq]
  choose B j b using h.bound
  let H := fun x => ∑ l, B l x / n
  have u : Integrable H := integrable_finsetSum _ fun l _ => (j l).div_const _
  have v (x) : Tendsto (fun m => scaled γ m φ x) atTop (𝓝 (master γ n φ x)) := by
    simp_rw [scaled_apply,master]
    exact tendsto_finsetSum _ fun l _ => (b l).limit x
  have k (m x) : |scaled γ m φ x| ≤ H x := by
    rw [scaled_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (b l).le x m)
  have y (x) : |master γ n φ x| ≤ H x := le_of_tendsto' (v x).abs fun m => k m x
  change Tendsto (fun m => ∫ x, |scaled γ m φ x - master γ n φ x|) atTop (𝓝 0)
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => ((scaled_integrable γ m i).sub' h.valid.int').abs.1) (u.add u) ?_ ?_
  · refine fun m => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (k m x) (y x))
  · exact ae_of_all _ fun x => by simpa using ((v x).sub_const (master γ n φ x)).abs

theorem generator_int (lo : -3 ≤ γ) (hi : γ ≤ 1) (d : ContDiff ℝ 2 φ)
    (s : HasCompactSupport φ) : Integrable (generator γ n φ) := by
  rw [funext (generator_eq_master γ φ)]
  exact (master_consistent lo hi n φ d s).int'

def compensatedStep (γ : ℝ) (m k : ℕ) (φ : Config n → ℝ) (r : Sample n) :=
  φ (ticks γ m (k+1) r) - φ (ticks γ m k r) -
    (schedule n).step m * generator γ n φ (ticks γ m k r)

theorem step_integrable (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (s : HasCompactSupport φ) (m k : ℕ) :
    Integrable (compensatedStep γ m k φ) (space n P) := by
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport s
  exact ((tick_int a γ m (k+1) i).sub (tick_int a γ m k i)).sub
    ((tick_int a γ m k (generator_int lo hi d s)).const_mul _)

theorem step_error (a : Scheme.Start (P.tensor n) M) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (d : ContDiff ℝ 2 φ) (s : HasCompactSupport φ) (m k : ℕ)
    {w : Test (Sample n)} (h : History k w) :
    |∫ r, compensatedStep γ m k φ r * w (driven r) ∂space n P| ≤
      (schedule n).step m * (M * lOne (scaled γ m φ - generator γ n φ)) := by
  have i : Integrable φ := d.continuous.integrable_of_hasCompactSupport s
  let err := scaled γ m φ - generator γ n φ
  have ei : Integrable err := (scaled_integrable γ m i).sub (generator_int lo hi d s)
  have j := (w.comp driven_meas).mul (tick_int a γ m k ei)
  have b := (w.comp driven_meas).mul (tick_int a γ m (k+1) i)
  have c := (w.comp driven_meas).mul (tick_int a γ m k ((batch γ m n).int i))
  have z := (w.comp driven_meas).mul (step_integrable a lo hi d s m k)
  simp only [Function.comp_apply,Test.comp_apply] at b c z
  have eq : (∫ r, compensatedStep γ m k φ r * w (driven r) ∂space n P) =
      (schedule n).step m * ∫ r, err (ticks γ m k r) * w (driven r) ∂space n P := by
    rw [← integral_const_mul]
    have v : (∫ r, φ (ticks γ m (k+1) r) * w (driven r) -
        (batch γ m n).apply φ (ticks γ m k r) * w (driven r) ∂space n P) = 0 := by
      rw [integral_sub b c,condition a γ m k h d.continuous s,sub_self]
    rw [← sub_zero (∫ r, compensatedStep γ m k φ r * w (driven r) ∂space n P),
      ← v,← integral_sub z (b.sub' c)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [Pi.sub_apply,compensatedStep,err,
      scaled,Pi.smul_apply,smul_eq_mul]
    have p := ((schedule n).pos m).ne'
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos ((schedule n).pos m)]
  apply mul_le_mul_of_nonneg_left _ ((schedule n).pos m).le
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (tick_bound a γ m k ei))
  refine integral_mono j.abs (tick_int a γ m k ei).abs (fun r => ?_)
  change |err _ * w (driven r)| ≤ |err _|
  rw [abs_mul,abs_of_nonneg (w.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (w.le_one _)

end KacLandau.SDE.Approx
end
