import KacLandau.AppendixNextKernel

/-! # Local commutator convergence for invariant coefficients -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)


theorem weak_of_smooth (d : ContDiff ℝ 1 f) : WeakAngular l f (tangent l f) := by
  intro φ a k
  have h := angular_ibp l (continuous_const (y := (1:ℝ))) (fun _ _ => rfl) a k d
  simp only [one_mul] at h
  have j := congrArg Neg.neg h
  simp only [neg_neg] at j
  simpa only [mul_comm] using j.symm

theorem lip (d : ContDiff ℝ 1 w) (k : HasCompactSupport w) :
    ∃ C, LipschitzWith C w := by
  obtain ⟨C,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous (d.continuous_fderiv (by decide))
  refine ⟨⟨C,(norm_nonneg _).trans (b 0)⟩,lipschitzWith_of_nnnorm_fderiv_le
    (d.differentiable one_ne_zero) (fun x => ?_)⟩
  exact b x

def err (l : Label n) (m : ℕ) (χ w f : Config n → ℝ) (x : Config n) :=
  χ x * remainder l m w f x

theorem err_int (i : Integrable f) (d : Continuous w) (k : HasCompactSupport w)
    (c : Continuous χ) (t : HasCompactSupport χ) : Integrable (err l m χ w f) :=
  (c.mul (rem_cont l m i d k)).integrable_of_hasCompactSupport t.mul_right

theorem cost (d : ContDiff ℝ 1 w) (k : HasCompactSupport w)
    (c : Continuous χ) (t : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m {f : Config n → ℝ}, Integrable f →
      lOne (err l m χ w f) ≤ C * lOne f ∧
      ∀ M : ℝ, (∀ᵐ y, |f y| ≤ M) → ∀ x, |err l m χ w f x| ≤ C * M := by
  obtain ⟨A,a⟩ := lip d k
  obtain ⟨B,b⟩ := t.mul_right.exists_bound_of_continuous (c.mul (firstV_cont l).norm)
  have pb : 0 ≤ B := (norm_nonneg _).trans (b 0)
  let D := ∫ x : Config n, envelope 0 x
  have pd : 0 ≤ D := integral_nonneg (env_pos _)
  refine ⟨B*A*D+1,by positivity,fun m f i => ?_⟩
  let F := (fun y => |f y|) ⋆[mul ℝ ℝ] envelope m
  have e (x) : |err l m χ w f x| ≤ B*A*F x := by
    have u : 0 ≤ F x := integral_nonneg fun y => mul_nonneg (abs_nonneg _) (env_pos _ _)
    have v := b x
    rw [Pi.mul_apply,norm_mul,norm_eq_abs,Real.norm_of_nonneg (norm_nonneg _)] at v
    rw [err,abs_mul]
    refine (mul_le_mul_of_nonneg_left (rem_le l m i a k x) (abs_nonneg _)).trans ?_
    exact le_trans (le_of_eq (show _ = |χ x| * ‖firstV l x‖ * A * F x by dsimp [F]; ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v (by positivity)) u)
  constructor
  · refine (integral_mono (err_int l m i d.continuous k c t).abs
      ((i.abs.integrable_convolution (mul ℝ ℝ) (envelope_int m)).const_mul _) e).trans ?_
    rw [integral_const_mul,env_lim m i]
    change B * (A:ℝ) * (lOne f * D) ≤ _
    linarith [lOne_nn f]
  intro M h x
  have pm : 0 ≤ M := by
    obtain ⟨y,hy⟩ := h.exists
    exact (abs_nonneg _).trans hy
  have y := conv_le (M := M) i.abs (h.mono (fun y hy => by rwa [abs_abs])) (envelope_cont m) (envelope_compact m) (env_pos m) x
  rw [envelope_mass] at y
  refine (e x).trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans y)
    (by positivity)).trans ?_)
  change B * (A:ℝ) * (M * D) ≤ _
  linarith


theorem err_smooth (d : ContDiff ℝ 1 w) (k : HasCompactSupport w)
    (a : ∀ s x, w (hit l s x) = w x)
    (c : Continuous χ) (t : HasCompactSupport χ)
    (u : ContDiff ℝ 1 g) (v : HasCompactSupport g) :
    Tendsto (fun m => lOne (err l m χ w g)) atTop (𝓝 0) := by
  have i : Integrable g := u.continuous.integrable_of_hasCompactSupport v
  have j : Integrable (tangent l g) :=
    (tangent_cont l u).integrable_of_hasCompactSupport (tangent_compact l v)
  have p := moll_mul_int j d.continuous k
  obtain ⟨A,r⟩ := t.exists_bound_of_continuous c
  obtain ⟨B,s⟩ := t.mul_right.exists_bound_of_continuous (c.mul d.continuous)
  have z := ((strong p).const_mul A).add ((strong j).const_mul B)
  rw [mul_zero,mul_zero,add_zero] at z
  refine squeeze_zero (fun _ => lOne_nn _) (fun m => ?_) z
  have x := ((int m p).sub p).abs.const_mul A
  have y := ((int m j).sub j).abs.const_mul B
  refine (integral_mono (err_int l m i d.continuous k c t).abs (x.add y)
    (fun q => ?_)).trans_eq ?_
  · have h := commute l m (moll_mul_int i d.continuous k) (weak_of_smooth l (d.mul u)) q
    rw [show tangent l (fun x => w x * g x) = fun x => w x * tangent l g x from
      funext (tangent_invariant l d a u)] at h
    dsimp only [Pi.add_apply,err,remainder,Pi.sub_apply]
    rw [h,commute l m i (weak_of_smooth l u)]
    generalize mollify m (fun x => w x * tangent l g x) q = P
    generalize mollify m (tangent l g) q = Q
    rw [show χ q * (P - w q * Q) =
        χ q * (P - w q * tangent l g q) - χ q * w q * (Q - tangent l g q) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (χ q * w q)]
    exact add_le_add (mul_le_mul_of_nonneg_right (by simpa using r q) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (by simpa using s q) (abs_nonneg _))
  rw [integral_add' x y,integral_const_mul,integral_const_mul]
  rfl

theorem commutator (d : ContDiff ℝ 1 w) (k : HasCompactSupport w)
    (a : ∀ s x, w (hit l s x) = w x)
    (c : Continuous χ) (t : HasCompactSupport χ) (i : Integrable f) :
    Tendsto (fun m => lOne (err l m χ w f)) atTop (𝓝 0) := by
  obtain ⟨C,p,h⟩ := cost l d k c t
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g,v,u,b⟩ := lOne_approx i (show 0 < ε/2/C by positivity)
  have j : Integrable g := u.continuous.integrable_of_hasCompactSupport v
  have y := err_smooth l d k a c t (u.of_le (by norm_cast)) v
  filter_upwards [y.eventually (gt_mem_nhds (half_pos he))] with m hm
  rw [dist_zero_right,Real.norm_of_nonneg (lOne_nn _)]
  have o := (err_int l m (i.sub j) d.continuous k c t).abs
  have r := (err_int l m j d.continuous k c t).abs
  refine lt_of_le_of_lt (integral_mono (err_int l m i d.continuous k c t).abs
    (o.add r) (fun x => ?_)) ?_
  · dsimp only [Pi.add_apply,err]
    rw [rem_sub l m i j d.continuous k,mul_sub]
    exact (show |χ x * remainder l m w f x| ≤ _ by
      simpa only [sub_add_cancel] using
        abs_add_le (χ x * remainder l m w f x - χ x * remainder l m w g x)
          (χ x * remainder l m w g x))
  rw [integral_add' o r]
  change lOne (err l m χ w (f-g)) + lOne (err l m χ w g) < ε
  linarith [(h m (i.sub j)).1,(le_div_iff₀ p).mp b]

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
