import KacLandau.ParabolicCompare

/-!
# Regularized laws between two spreading Gaussian densities

Every positive viscosity is allowed. A choice of density representatives
makes the initial condition and both Gaussian bounds pointwise.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.ViscousWalk
open Heat

variable {n : ℕ} {d t ε γ T M : ℝ} {χ : ℝ → ℝ}

variable {P F : PDF (Config n)} {S : Scheme (Config n)}
  {a : Scheme.Start P M} {r : S.Reversible} {c A : ℝ}

theorem replace_limit (l : Scheme.Limit a r t F)
    {Q : PDF (Config n)} (e : Q.val =ᵐ[volume] F.val) (b : ∀ x, Q x ≤ M) :
    Scheme.Limit a r t Q := by
  refine ⟨b,fun g v => ?_,fun w => ?_⟩
  · have z : (∫ x, Q x * g x) = ∫ x, F x * g x :=
      integral_congr_ae (e.mono fun _ hx => congrArg (· * _) hx)
    rw [z]
    exact l.l2 g v
  · have z : pair Q.val w = pair F.val w :=
      integral_congr_ae (e.mono fun _ hx => congrArg (· * _) hx)
    rw [z]
    exact l.test w

theorem spread_cap (p : 0 < ε) (t : ℝ) (x : Config n) : spread ε n t x ≤ C n := by
  have h : 1 ≤ width ε t := le_add_of_nonneg_right (by positivity)
  have d := width_pos p t
  rw [spread,K,Entropy.gaussian]
  refine mul_le_of_le_one_right amplitude.le (exp_le_one_iff.mpr ?_)
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (log_nonneg h)).trans (div_nonneg (energy_nn x) (by positivity)))

theorem choose_between (l : Scheme.Limit a r t F)
    (u : Config n → ℝ) (m : Measurable u) (cp : 0 < c) (b : c ≤ A)
    (q : ∀ x, 0 < u x) (k : ∀ x, A * u x ≤ M)
    (h : ∀ᵐ x, c * u x ≤ F x ∧ F x ≤ A * u x) :
    ∃ G : PDF (Config n), Scheme.Limit a r t G ∧
      ∀ x, c * u x ≤ G x ∧ G x ≤ A * u x := by
  let v := fun x => min (A * u x) (max (c * u x) (F x))
  have e : v =ᵐ[volume] F.val := h.mono fun x hx =>
    (congrArg (min (A * u x)) (max_eq_right hx.1)).trans (min_eq_right hx.2)
  have j (x) : c * u x ≤ v x := le_min
    (mul_le_mul_of_nonneg_right b (q x).le) (le_max_left _ _)
  have y (x) : v x ≤ A * u x := min_le_left _ _
  let G : PDF (Config n) :=
    ⟨v,(measurable_const.mul m).min ((measurable_const.mul m).max F.meas),
      fun x => (mul_pos cp (q x)).le.trans (j x),F.int.congr e.symm,
      (integral_congr_ae e).trans F.mass⟩
  exact ⟨G,replace_limit l e (fun x => (y x).trans (k x)),fun x => ⟨j x,y x⟩⟩

theorem gaussian_limits_profile (p : 0 < ε) (cut : Profile χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (cp : 0 < c) (b : ∀ x, c * Heat.law n x ≤ P x ∧ P x ≤ A * Heat.law n x) :
    ∃ (s : Scheme.Start P (A * C n)) (G : ℝ → PDF (Config n)), G 0 = P ∧
      (∀ t, Scheme.Limit s (reversible_profile γ p cut n) t (G t)) ∧
      ∀ t ≥ 0, ∀ x, c * spread ε n t x ≤ G t x ∧ G t x ≤ A * spread ε n t x := by
  have ca : c ≤ A := le_of_mul_le_mul_right ((b 0).1.trans (b 0).2)
    (by rw [law_eq]; exact K_pos _ _)
  have ap := cp.trans_le ca
  have k (t) (x : Config n) := mul_le_mul_of_nonneg_left (spread_cap p t x) ap.le
  have cap (x) : P x ≤ A * C n := (b x).2.trans (by simpa only [zero_width] using k 0 x)
  obtain ⟨s⟩ := Scheme.Start.exists_of_cap (mul_pos ap amplitude) (ae_of_all _ cap)
  have a (t : ℝ) : ∃ G : PDF (Config n), Scheme.Limit s (reversible_profile γ p cut n) t G ∧
      (t = 0 → G = P) ∧ (0 ≤ t → ∀ x, c * spread ε n t x ≤ G x ∧ G x ≤ A * spread ε n t x) := by
    obtain ⟨F,l⟩ := exists_limit s (reversible_profile γ p cut n) (consistent_profile γ p cut n lo hi) t
    rcases lt_trichotomy t 0 with h|h|h
    · exact ⟨F,l,fun e => (h.ne e).elim,fun e => (h.not_ge e).elim⟩
    · subst t
      have e : F.prob = P.prob := Scheme.Limit.initial (F := fun _ => F) l
      exact ⟨P,replace_limit l (PDF.same e.symm) cap,fun _ => rfl,
        fun _ => by simpa only [zero_width] using b⟩
    obtain ⟨G,g,y⟩ := choose_between l (spread ε n t) (K_smooth _).continuous.measurable
      cp ca (K_pos _) (k t) (sandwich_profile p cut lo hi (ae_of_all _ b) h.le l)
    exact ⟨G,g,fun e => (h.ne' e).elim,fun _ => y⟩
  choose G g i y using a
  exact ⟨s,G,i 0 rfl,g,y⟩

theorem gaussian_limits (p : 0 < ε) (cut : Truncation χ) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (cp : 0 < c) (b : ∀ x, c * Heat.law n x ≤ P x ∧ P x ≤ A * Heat.law n x) :
    ∃ (s : Scheme.Start P (A * C n)) (G : ℝ → PDF (Config n)), G 0 = P ∧
      (∀ t, Scheme.Limit s (reversible γ p cut n) t (G t)) ∧
      ∀ t ≥ 0, ∀ x, c * spread ε n t x ≤ G t x ∧ G t x ≤ A * spread ε n t x :=
  gaussian_limits_profile p (cut : Profile χ) lo hi cp b

end KacLandau.Barrier.ViscousWalk
end
