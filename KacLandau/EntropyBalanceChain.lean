import KacLandau.BarrierEntropyEnergy

/-!
# Appendix A. Chain rule for the regularized entropy equation

The angular part is differentiated on the collision orbits. Taking the
second derivative on straight lines gives the artificial heat contribution.
-/

noncomputable section
open Set Filter MeasureTheory Finset Real
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ ε : ℝ} {χ : ℝ → ℝ} {f : Config n → ℝ}

def density (f : Config n → ℝ) (x : Config n) := f x * log (f x)

def thermal (f : Config n → ℝ) (x : Config n) :=
  (∑ i : Fin n, ∑ a : Axis, (fderiv ℝ f x (Pi.single i (basis a)))^2) / f x

def loss (γ ε : ℝ) (χ : ℝ → ℝ) (f : Config n → ℝ) (x : Config n) :=
  (∑ l : Label n, square l (rate γ ε χ l) f x) + ε * thermal f x

theorem square_nn (c : Cut χ) (γ ε : ℝ) (l : Label n) {x : Config n} (hx : 0 ≤ f x) :
    0 ≤ square l (rate γ ε χ l) f x :=
  div_nonneg (mul_nonneg (div_nonneg
    (mul_nonneg (c.unit _).1 (Real.rpow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _))
    (sq_nonneg _)) hx

theorem thermal_nn {x : Config n} (hx : 0 ≤ f x) : 0 ≤ thermal f x :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hx

theorem loss_nn (c : Cut χ) (γ : ℝ) (he : 0 < ε) {x : Config n} (hx : 0 ≤ f x) :
    0 ≤ loss γ ε χ f x :=
  add_nonneg (sum_nonneg fun l _ => square_nn c γ ε l hx) (mul_nonneg he.le (thermal_nn hx))

theorem entropy_deriv {g : ℝ → ℝ} {t p : ℝ} (d : HasDerivAt g p t) (h : 0 < g t) :
    HasDerivAt (fun s => g s * log (g s)) ((1 + log (g t)) * p) t := by
  rw [show (1 + log (g t)) * p = p * log (g t) + g t * (p / g t) by field_simp; ring]
  exact d.mul (d.log h.ne')

theorem entropy_second {g p : ℝ → ℝ} {q : ℝ} (d : ∀ t, HasDerivAt g (p t) t)
    (e : HasDerivAt p q 0) (h : ∀ t, 0 < g t) :
    deriv (deriv (fun s => g s * log (g s))) 0 =
      (1 + log (g 0)) * q + (p 0)^2 / g 0 := by
  rw [show deriv (fun s => g s * log (g s)) =
    (fun s => (1 + log (g s)) * p s) from funext fun s => (entropy_deriv (d s) (h s)).deriv]
  refine ((((d 0).log (h 0).ne').const_add 1).mul e).deriv.trans ?_
  ring

theorem density_smooth (d : ContDiff ℝ 2 f) (h : ∀ x, 0 < f x) :
    ContDiff ℝ 2 (density f) :=
  d.mul (d.log (fun x => (h x).ne'))

theorem angular_density (d : ContDiff ℝ 2 f) (h : ∀ x, 0 < f x)
    (l : Label n) (x : Config n) :
    angular l (density f) x =
      (1 + log (f x)) * angular l f x + (tangent l f x)^2 / f x := by
  have a := chain_twice l f x d
  rw [angular_eq l f x d]
  simpa only [angular,density,orbit,hit,collide_zero] using!
    entropy_second a.first (a.second 0) (fun s => h _)

theorem line_second (d : ContDiff ℝ 2 f) (x u : Config n) :
    deriv (deriv (fun s : ℝ => f (x + s • u))) 0 = fderiv ℝ (fderiv ℝ f) x u u ∧
    deriv (fun s : ℝ => f (x + s • u)) 0 = fderiv ℝ f x u ∧
    ∀ s : ℝ, DifferentiableAt ℝ (fun t : ℝ => f (x + t • u)) s := by
  let p (s : ℝ) := fderiv ℝ f (x + s • u) u
  have k (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • u) u s := by
    simpa using ((hasDerivAt_id' s).smul_const u).const_add x
  have g (s : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • u)) (p s) s :=
    (d.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s (k s)
  have a := d.fderiv_right (m := 1) (by norm_num)
  have z := ((a.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 (k 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) u)
  rw [show deriv (fun s : ℝ => f (x + s • u)) = p from funext fun s => (g s).deriv]
  exact ⟨by simpa [p,Function.comp_def] using z.deriv, by simp [p],
    fun s => (g s).differentiableAt⟩

theorem line_density (d : ContDiff ℝ 2 f) (h : ∀ x, 0 < f x) (x u : Config n) :
    fderiv ℝ (fderiv ℝ (density f)) x u u =
      (1 + log (f x)) * fderiv ℝ (fderiv ℝ f) x u u + (fderiv ℝ f x u)^2 / f x := by
  obtain ⟨a,b,c⟩ := line_second d x u
  have v : ContDiff ℝ 2 (fun t : ℝ => f (x + t • u)) := d.comp (by fun_prop)
  have w : ContDiff ℝ (1 + 1) (fun t : ℝ => f (x + t • u)) := v.of_le (by norm_num)
  have e := (ContDiff.deriv' (n := 1) w).differentiable (by decide) 0
  rw [← (line_second (density_smooth d h) x u).1]
  simpa only [a,b,zero_smul,add_zero,density] using
    entropy_second (fun s => (c s).hasDerivAt) e.hasDerivAt (fun s => h _)

theorem regularized_density (γ ε : ℝ) (χ : ℝ → ℝ) (d : ContDiff ℝ 2 f)
    (h : ∀ x, 0 < f x) (x : Config n) :
    regularized γ ε χ n (density f) x =
      (1 + log (f x)) * regularized γ ε χ n f x + loss γ ε χ f x := by
  have e : laplacian (density f) x = (1 + log (f x)) * laplacian f x + thermal f x := by
    simp only [laplacian,thermal,line_density d h,sum_add_distrib,mul_sum,sum_div]
  rw [regularized_angular _ _ _ (density_smooth d h),regularized_angular _ _ _ d,
    e,loss,mul_add (1 + _),add_add_add_comm ((1 + _) * _),mul_sum,← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun l _ => by rw [angular_density d h,square,rate]; ring
  ring

end KacLandau.Barrier.Entropy
end
