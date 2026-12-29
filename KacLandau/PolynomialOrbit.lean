import KacLandau.ShellCut

/-! # Closed finite-dimensional spaces of tests for Maxwell molecules

A collision acts by a linear map on configurations. Thus it preserves
the span of coordinate monomials of any fixed degree. For γ = 0, this
is also true of the generator. Multiplication by an energy cutoff produces
compactly supported tests without changing the coefficient matrix.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.MaxwellMolecules

abbrev Index (n : ℕ) := Fin n × Axis
variable {n : ℕ}

def coord (i : Index n) : Config n →L[ℝ] ℝ :=
  (EuclideanSpace.proj i.2).comp (ContinuousLinearMap.proj i.1)

def unit (i : Index n) : Config n := Pi.single i.1 (basis i.2)

@[simp] theorem coord_apply (i : Index n) (x) : coord i x = x i.1 i.2 := rfl

theorem expansion (x : Config n) : ∑ i, coord i x • unit i = x := by
  funext j
  apply PiLp.ext
  intro a
  change coord (j,a) (∑ i, coord i x • unit i) = coord (j,a) x
  rw [map_sum, Fintype.sum_prod_type]
  simp [unit, Pi.single_apply, basis_apply, apply_ite (fun u : Velocity => u a)]

def action (l : Label n) (s : ℝ) : Config n ≃ₗ[ℝ] Config n :=
  collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 s

theorem transform (x : Config n) (l : Label n) (s : ℝ) (i : Index n) :
    coord i (hit l s x) = ∑ j, coord i (hit l s (unit j)) * coord j x := by
  have h := congrArg (fun y => coord i (action l s y)) (expansion x).symm
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h.trans (sum_congr rfl fun _ _ => mul_comm _ _)

variable {I : Type} [Fintype I] (u : I → Index n)

def mono (x : Config n) := ∏ i, coord (u i) x

theorem smooth : ContDiff ℝ 2 (mono u) :=
  contDiff_prod (f := fun i => (coord (u i) : Config n → ℝ)) fun _ _ =>
    ContinuousLinearMap.contDiff _

def coeff (l : Label n) (v : I → Index n) (s : ℝ) :=
  ∏ i, coord (u i) (hit l s (unit (v i)))

variable [DecidableEq I]

theorem expand_orbit (l : Label n) (x : Config n) :
    orbit l (mono u) x = fun s => ∑ v, coeff u l v s * mono v x := by
  classical
  funext s
  unfold orbit mono coeff
  refine (prod_congr rfl fun i _ => transform x l s (u i)).trans ?_
  simp only [Fintype.prod_sum,prod_mul_distrib]

omit [DecidableEq I] in
theorem coeff_smooth (l : Label n) (v : I → Index n) : ContDiff ℝ 2 (coeff u l v) := by
  refine contDiff_prod (f := fun i s => coord (u i) (hit l s (unit (v i)))) fun i _ =>
    (coord (u i)).contDiff.comp ?_
  unfold hit collide push turn
  fun_prop

theorem deriv_expansion {J : Type} [Fintype J] (c : J → ℝ → ℝ) (p : J → ℝ)
    (h : ∀ j, Differentiable ℝ (c j)) :
    deriv (fun t => ∑ j, c j t * p j) = fun s => ∑ j, deriv (c j) s * p j := by
  funext s
  rw [deriv_fun_sum (A := fun j t => c j t * p j)
    (fun j _ => (h j s).mul_const _)]
  simp only [deriv_mul_const_field]

theorem angular_expansion (l : Label n) (x : Config n) :
    angular l (mono u) x = ∑ v, deriv (deriv (coeff u l v)) 0 * mono v x := by
  have d (v) := (contDiff_succ_iff_deriv (n := 1)).mp (coeff_smooth u l v)
  rw [angular, expand_orbit,deriv_expansion _ _ (fun v => (d v).1),
    deriv_expansion (fun v => deriv (coeff u l v)) _ (fun v => (d v).2.2.differentiable (by decide))]

def matrix (v : I → Index n) : ℝ :=
  ∑ l, deriv (deriv (coeff u l v)) 0 / n

def test (k : ℕ) := shellCut k * mono u

omit [DecidableEq I] in
theorem test_smooth (k : ℕ) : ContDiff ℝ 2 (test u k) :=
  (shellCut_smooth k).mul (smooth u)

omit [DecidableEq I] in
theorem test_compact (k : ℕ) : HasCompactSupport (test u k) :=
  (shellCut_support k).mul_right

theorem closed (k : ℕ) (x : Config n) :
    landauMaster 0 n (test u k) x = ∑ v, matrix u v * test v k x := by
  unfold test
  rw [shellCut_mul _ _ (smooth u), ← master_eq 0 (smooth u)]
  simp only [master, angular_expansion, Real.rpow_zero, one_mul, Pi.mul_apply,
    matrix,sum_mul, sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun l _ => ?_
  ring

end KacLandau.MaxwellMolecules
end
