import KacLandau.ParabolicShift

/-!
# L¹ consistency at fixed positive viscosity

The angular and Euclidean second differences have separate integrable
envelopes. This also treats the Coulomb exponent without a derivative of χ.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
variable {n : ℕ} {ε : ℝ} {χ : ℝ → ℝ} (γ : ℝ) (p : 0 < ε) (cut : Profile χ)

variable (φ : Config n → ℝ) (x : Config n)

def increment (m : ℕ) (j : Directions n) (φ : Config n → ℝ) (x : Config n) :=
  ((grid ε cut n).step m)⁻¹ * ((choices γ p cut m n).edges j).delta φ x

theorem increment_angular (m : ℕ) (l : Label n) :
    increment γ p cut m (.inl l) φ x =
    χ (‖rel l x‖ / ε) * discrete γ m l φ x := by
  have h := (radius_pos m).ne'
  have b := (portion_pos ε n).ne'
  have a := cut.pos.ne'
  have e : (1:ℝ) ≤ n := by exact_mod_cast l.1.pos
  have a := zero_lt_one.trans_le e
  simp only [increment,choices,Sum.elim_inl,rotation,Jump.delta,grid,rate,discrete,centered,
    orbit,hit,collide_zero]
  field_simp

theorem increment_heat (m : ℕ) (i : Fin n × Axis) :
    increment γ p cut m (.inr i) φ x =
    ε * centered (fun s : ℝ => φ (x + s • axis i)) (radius m) := by
  have h := (radius_pos m).ne'
  have b := (portion_pos ε n).ne'
  have a := cut.pos.ne'
  simp only [increment,choices,Sum.elim_inr,thermal,Jump.delta,grid,centered,
    zero_smul,add_zero]
  field_simp

def component (γ ε : ℝ) (χ : ℝ → ℝ) (j : Directions n) (φ : Config n → ℝ) (x : Config n) :=
  Sum.elim (fun l => χ (‖rel l x‖ / ε) * (‖rel l x‖ ^ γ * angular l φ x) / n)
    (fun i => ε * fderiv ℝ (fderiv ℝ φ) x (axis i) (axis i)) j

variable {φ}

def HeatEnvelope (φ : Config n → ℝ) : Prop :=
  ∀ u : Config n, ∃ D : Config n → ℝ, Integrable D ∧ ∀ y m,
    |centered (fun s : ℝ => φ (y + s • u)) (radius m)| ≤ D y

theorem part (d : ContDiff ℝ 2 φ) (k : HeatEnvelope φ) (a : Domain γ φ)
    (j : Directions n) :
    ∃ D : Config n → ℝ, Integrable D ∧
      (∀ y m, |increment γ p cut m j φ y| ≤ D y) ∧
      (∀ y, Tendsto (fun m => increment γ p cut m j φ y) atTop
        (𝓝 (component γ ε χ j φ y))) := by
  rcases j with l | i
  · obtain ⟨B,I,b⟩ := a.bound l
    refine ⟨_,(I.div_const n).const_mul cut.height,fun y m => ?_,fun y => ?_⟩
    · have c := cut.range (‖rel l y‖ / ε)
      rw [increment_angular,abs_mul,abs_of_nonneg c.1]
      exact mul_le_mul c.2 (b.le y m) (abs_nonneg _) cut.pos.le
    · simp only [increment_angular,component,Sum.elim_inl]
      rw [mul_div_assoc]
      exact (b.limit y).const_mul _
  · obtain ⟨B,I,b⟩ := k (axis i)
    refine ⟨_,I.const_mul ε,fun y m => ?_,fun y => ?_⟩
    · rw [increment_heat,abs_mul,abs_of_nonneg p.le]
      exact mul_le_mul_of_nonneg_left (b y m) p.le
    · simp only [increment_heat,component,Sum.elim_inr]
      exact (along_line d y _).const_mul _

def slope (m : ℕ) (φ : Config n → ℝ) :=
  ((grid ε cut n).step m)⁻¹ • ((choices γ p cut m n).apply φ - φ)

theorem slope_apply (m : ℕ) : slope γ p cut m φ x =
    ∑ j, increment γ p cut m j φ x := by
  simp only [slope,Pi.smul_apply,Pi.sub_apply,Mix.apply,smul_eq_mul,add_sub_cancel_left,
    mul_sum,increment]

theorem total_component (d : ContDiff ℝ 2 φ) :
    regularized γ ε χ n φ x = ∑ j, component γ ε χ j φ x := by
  rw [regularized_angular _ _ _ d, Fintype.sum_sum_type]
  simp only [component, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    laplacian, mul_sum, axis]

theorem valid {f : Config n → ℝ} (d : ContDiff ℝ 2 f) (k : HeatEnvelope f)
    (h : Domain γ f) : (walk_profile γ p cut n).Valid f (regularized γ ε χ n f) := by
  choose D i b l using part γ p cut d k h
  let H := fun y => ∑ j, D j y
  have r : Integrable H := integrable_finsetSum _ fun j _ => i j
  have a (y) : Tendsto (fun m => slope γ p cut m f y) atTop
      (𝓝 (regularized γ ε χ n f y)) := by
    simp_rw [slope_apply,total_component _ _ d]
    exact tendsto_finsetSum _ fun j _ => l j y
  have u (m y) : |slope γ p cut m f y| ≤ H y := by
    rw [slope_apply]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => b j y m)
  have v (y) : |regularized γ ε χ n f y| ≤ H y := le_of_tendsto' (a y).abs fun m => u m y
  have w (m) : Integrable (slope γ p cut m f) :=
    (((choices γ p cut m n).int h.int).sub h.int).smul _
  have z : Integrable (regularized γ ε χ n f) := r.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun m => (w m).1) (ae_of_all _ a))
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (v y))
  refine Mix.valid (grid ε cut n) (fun m => choices γ p cut m n) h.int z ?_
  change Tendsto (fun m => ∫ y, |slope γ p cut m f y - regularized γ ε χ n f y|) atTop (𝓝 0)
  rw [← integral_zero (Config n) ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun m => ((w m).sub' z).abs.1) (r.add r) ?_ ?_
  · refine fun m => ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (u m y) (v y))
  · exact ae_of_all _ fun y => by
      simpa using ((a y).sub_const (regularized γ ε χ n f y)).abs

theorem consistent_profile (n : ℕ) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    (walk_profile γ p cut n).Consistent (regularized γ ε χ n) := by
  intro f d k
  have h := domain_of_orbits lo hi (d.continuous.integrable_of_hasCompactSupport k)
    (fun l => compact_orbit l f d k)
  exact valid γ p cut d (heat_dom d k) h

theorem consistent (t : Truncation χ) (n : ℕ) (lo : -3 ≤ γ) (hi : γ ≤ 1) :
    (walk γ p t n).Consistent (regularized γ ε χ n) :=
  consistent_profile γ p (t : Profile χ) n lo hi

end KacLandau.Barrier.ViscousWalk
end
