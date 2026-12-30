import KacLandau.ParabolicSpaceTaylor

/-! # Short-time expansion by reversibility and local test functions -/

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

def probe (x : Config n) (m : ℕ) : PDF (Config n) where
  val := translate m x
  meas := (translate_test m x).smooth.continuous.measurable
  nonneg y := kernel_nn m _
  int := (translate_test m x).smooth.continuous.integrable_of_hasCompactSupport
    (translate_compact m x)
  mass := by
    have : (volume : Measure (Config n)).IsNegInvariant := ⟨(measurePreserving_pi
      (fun _ : Fin n => (volume : Measure Velocity)) (fun _ => volume)
      (fun _ => (LinearIsometryEquiv.neg ℝ (E := Velocity)).measurePreserving)).map_eq⟩
    exact (integral_sub_left_eq_self (kernel m) volume x).trans (kernel_one m)

theorem probe_limit (x : Config n) (d : Continuous u) :
    Tendsto (fun m => ∫ y, u y ∂(probe x m).prob) atTop (𝓝 (u x)) := by
  refine (pt d x).congr fun m => ?_
  rw [PDF.expect,mollify,MeasureTheory.convolution_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

def Reverse (L : Generator (Config n)) (P : PDF (Config n)) (t : ℝ)
    (u : Config n → ℝ) : Prop :=
  ∀ x m, ∃ U, BoundedWeak L 1 (probe x m) U ∧
    (∫ y, u y ∂(probe x m).prob) = ∫ y, P y ∂(U t).prob

theorem reverse_of_limit (d : S.Consistent (regularized γ ε χ n)) (l : Scheme.Limit s r t (F t))
    (a : u =ᵐ[volume] (F t).val) : Reverse (regularized γ ε χ n) P t u := by
  intro x m
  obtain ⟨B,b⟩ := (translate_compact m x).exists_bound_of_continuous
    (translate_test m x).smooth.continuous
  have k : ∀ᵐ y, probe x m y ≤ max 1 B := ae_of_all _ fun y =>
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (b y)).trans (le_max_right _ _))
  obtain ⟨w⟩ := Scheme.Start.exists_of_cap (zero_lt_one.trans_le (le_max_left _ _)) k
  choose U z using ViscousWalk.exists_limit w r d
  refine ⟨U,d.weak z,?_⟩
  rw [(z t).forward P.int,l.dual,PDF.expect,PDF.expect,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [a,w.eq] with y hy ey
  rw [hy,ey]
  ring

theorem germ_operator (γ ε : ℝ) (χ : ℝ → ℝ) (e : u =ᶠ[𝓝 x] v) :
    regularized γ ε χ n u =ᶠ[𝓝 x] regularized γ ε χ n v := by
  have a := e.fderiv (𝕜 := ℝ)
  have b := a.fderiv (𝕜 := ℝ)
  filter_upwards [a,b] with y hy zy
  unfold regularized relGrad relHess laplacian
  rw [hy,zy]

theorem constant_zero (γ ε : ℝ) (χ : ℝ → ℝ) (q : ℝ) :
    regularized γ ε χ n (fun _ => q) = fun _ => 0 := by
  funext y
  rw [regularized_angular _ _ _ contDiff_const]
  simp [angular_eq _ _ _ (contDiff_const (c := q)),curvature,laplacian]

theorem poly_one (γ ε : ℝ) (χ : ℝ → ℝ)
    (a : θ =ᶠ[𝓝 x] fun _ => 1) (t : ℝ) (k : ℕ) :
    polynomial (regularized γ ε χ n) θ (k+1) t x = 1 := by
  have b (i : ℕ) : ((regularized γ ε χ n)^[i+1] θ) =ᶠ[𝓝 x] fun _ => 0 := by
    induction i with
    | zero =>
      simpa only [zero_add,Function.iterate_one,constant_zero] using germ_operator γ ε χ a
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      simpa only [constant_zero] using germ_operator γ ε χ ih
  unfold polynomial poly
  rw [Finset.sum_range_succ']
  simp only [fun i => (b i).eq_of_nhds,mul_zero,Finset.sum_const_zero,zero_add,
    pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,Function.iterate_zero_apply,a.eq_of_nhds]

end KacLandau.Parabolic.Interior
end
