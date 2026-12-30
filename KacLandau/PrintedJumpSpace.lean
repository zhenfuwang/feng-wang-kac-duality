import KacLandau.PrintedJumpVolume
import KacLandau.BarrierEnergyTest

/-! # Uniform second derivative estimates in a shrinking layer

A translation and dilation express each second derivative as the value of
a continuous function on one fixed compact set, times the inverse cube of
the thickness. The lifted test stays smooth at thickness zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KacLandau.Appendix.Printed
open Barrier Hard
open scoped RealInnerProductSpace

def stripProbe (f : Config 2 → ℝ) (a h : ℝ) (x : Config 2) :=
  f x * (deriv cutoffProfile ((s x-1)/h+a) / h)

variable {f : Config 2 → ℝ}

theorem stripProbe_smooth (d : ContDiff ℝ ∞ f) (a h : ℝ) : ContDiff ℝ ∞ (stripProbe f a h) := by
  unfold stripProbe
  have := profile_deriv_smooth
  have := s_smooth
  fun_prop

private abbrev Params := Config 2 × ℝ × ℝ

private def lifted (f : Config 2 → ℝ) (v : Params × Config 2) : ℝ :=
  f (v.1.1 + v.1.2.1 • v.2) *
    deriv cutoffProfile (v.1.2.2 + 2 * ⟪z v.1.1, z v.2⟫ + v.1.2.1 * s v.2)

private theorem lift_diff (d : ContDiff ℝ ∞ f) : ContDiff ℝ 2 (lifted f) := by
  refine ContDiff.of_le (n := ∞) ?_ (by norm_cast)
  have a := profile_deriv_smooth
  have c := s_smooth
  have l : ContDiff ℝ ∞ (fun v : Params × Config 2 => ⟪z v.1.1,z v.2⟫) :=
    (z_smooth.comp (show ContDiff ℝ ∞ (fun v : Params × Config 2 => v.1.1) by fun_prop)).inner ℝ
      (z_smooth.comp contDiff_snd)
  have sc : ContDiff ℝ ∞ (fun v : Params × Config 2 => v.1.1 + v.1.2.1 • v.2) := by fun_prop
  refine (d.comp sc).mul (a.comp (show ContDiff ℝ ∞ (fun v : Params × Config 2 =>
    v.1.2.2 + 2 * ⟪z v.1.1,z v.2⟫ + v.1.2.1 * s v.2) from ?_))
  exact ((show ContDiff ℝ ∞ (fun v : Params × Config 2 => v.1.2.2) by fun_prop).add
    (contDiff_const.mul l)).add
      ((show ContDiff ℝ ∞ (fun v : Params × Config 2 => v.1.2.1) by fun_prop).mul
        (c.comp contDiff_snd))

private theorem family_cont {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Y × Config 2 → ℝ} (d : ContDiff ℝ 2 G) :
    Continuous (fun v : Y => laplacian (fun y => G (v,y)) 0) := by
  let L : Config 2 →L[ℝ] Y × Config 2 :=
    (0 : Config 2 →L[ℝ] Y).prod (ContinuousLinearMap.id ℝ _)
  have a (v : Y) (y : Config 2) : HasFDerivAt (fun w => (v,w)) L y :=
    (hasFDerivAt_const v y).prodMk (hasFDerivAt_id y)
  have e (u : Config 2) (v : Y) :
      dd u u (fun y => G (v,y)) 0 = dd (L u) (L u) G (v,0) :=
    dd_comp u u 0 L (a v) (by fun_prop) d
  have c := (d.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by decide)
  have r (u : Config 2) : Continuous (fun v : Y => dd u u (fun y => G (v,y)) 0) := by
    simp only [e]
    have t : Continuous (dd (L u) (L u) G) :=
      (c.clm_apply continuous_const).clm_apply continuous_const
    exact t.comp (continuous_id.prodMk continuous_const)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => r (Pi.single i (basis j))

private theorem affine_lap (x : Config 2) (h : ℝ) (d : ContDiff ℝ 2 f) :
    laplacian (fun y => f (x+h • y)) 0 = h^2 * laplacian f x := by
  let L := h • ContinuousLinearMap.id ℝ (Config 2)
  have e (u : Config 2) := dd_comp u u 0 L (p := fun y => x+h • y)
    (fun _ => L.hasFDerivAt.const_add x) (by fun_prop) d
  simp only [dd,L,_root_.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_zero,add_zero,
    smul_eq_mul,← mul_assoc,← sq] at e
  simp only [laplacian,e,Finset.mul_sum]

private theorem lap_stripProbe (d : ContDiff ℝ ∞ f) {h : ℝ} (p : 0 < h) (a : ℝ) (x : Config 2) :
    laplacian (fun y => lifted f ((x,h,(s x-1)/h+a),y)) 0 =
      h^3 * laplacian (stripProbe f a h) x := by
  have eq : (fun y => lifted f ((x,h,(s x-1)/h+a),y)) =
      fun y => h * stripProbe f a h (x+h • y) := by
    funext y
    have l : z (x+h • y) = z x + h • z y := by simp [z,smul_sub]; abel
    have e : (s (x+h • y)-1)/h+a =
        (s x-1)/h+a + 2 * ⟪z x,z y⟫ + h * s y := by
      simp only [s,l,norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      field_simp
      ring
    rw [lifted,stripProbe,e]
    field_simp
  have c : ContDiff ℝ 2 (stripProbe f a h) := (stripProbe_smooth d a h).of_le (by simp)
  have d' : ContDiff ℝ 2 (fun y => stripProbe f a h (x+h • y)) :=
    c.comp (show ContDiff ℝ 2 (fun y => x+h • y) by fun_prop)
  rw [eq,laplacian_mul d',affine_lap x h c]
  ring

private theorem stripProbe_zero {a h : ℝ} {x : Config 2}
    (u : x ∉ tsupport f ∨ (s x-1)/h+a ∉ Icc (1:ℝ) 2) :
    stripProbe f a h x = 0 ∧ laplacian (stripProbe f a h) x = 0 := by
  have q : stripProbe f a h =ᶠ[𝓝 x] fun _ => 0 := by
    rcases u with u|u
    · filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds u] with y hy
      rw [stripProbe,image_eq_zero_of_notMem_tsupport hy,zero_mul]
    have c : Continuous (fun y => (s y-1)/h+a) := by have := s_smooth.continuous; fun_prop
    filter_upwards [c.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds u)] with y hy
    change (s y-1)/h+a ∉ Icc (1:ℝ) 2 at hy
    have l : deriv cutoffProfile ((s y-1)/h+a) = 0 := by
      rcases lt_or_ge ((s y-1)/h+a) 1 with l|l
      · exact profile_deriv_lt l
      exact profile_deriv_gt (lt_of_not_ge fun r => hy ⟨l,r⟩)
    rw [stripProbe,l,zero_div,mul_zero]
  refine ⟨q.self_of_nhds,?_⟩
  simp [laplacian,((q.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))]

theorem stripProbe_bound (d : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ a ∈ Icc (0:ℝ) 3, ∀ h ∈ Ioc (0:ℝ) 1, ∀ x,
      |stripProbe f a h x| ≤ D/h ∧ |laplacian (stripProbe f a h) x| ≤ D/h^3 ∧
      (x ∉ layer R h → stripProbe f a h x = 0 ∧ laplacian (stripProbe f a h) x = 0) := by
  obtain ⟨r,y⟩ := k.isCompact.bddAbove_image energy_cont.continuousOn
  have sk : IsCompact (tsupport f ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) 2)) :=
    k.isCompact.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B,v⟩ := sk.bddAbove_image (family_cont (lift_diff d)).abs.continuousOn
  obtain ⟨U,w⟩ := k.exists_bound_of_continuous d.continuous
  obtain ⟨V,z⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).bddAbove_image
    profile_deriv_smooth.continuous.abs.continuousOn
  let D := 1 + |B| + |U*V|
  have q : 0 < D := by unfold D; positivity
  refine ⟨D,1+|r|,q,by positivity,?_⟩
  intro a ha h hh x
  have p := hh.1
  by_cases j : x ∈ tsupport f ∧ (s x-1)/h+a ∈ Icc (1:ℝ) 2
  · have t := y (mem_image_of_mem energy j.1)
    have e := z (mem_image_of_mem _ j.2)
    have l := v (mem_image_of_mem _ (show (x,h,(s x-1)/h+a) ∈
      tsupport f ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (1:ℝ) 2) from ⟨j.1,⟨p.le,hh.2⟩,j.2⟩))
    refine ⟨?_,?_,fun u => (u ⟨?_,?_,?_⟩).elim⟩
    · rw [stripProbe,abs_mul,abs_div,abs_of_pos p,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (w x) e (abs_nonneg _) ((norm_nonneg _).trans (w x))).trans
          (by unfold D; linarith [le_abs_self (U*V),abs_nonneg B])) p.le
    · simp only [lap_stripProbe d p,abs_mul,abs_of_pos (pow_pos p 3)] at l
      rw [le_div_iff₀' (pow_pos p 3)]
      exact l.trans (by unfold D; linarith [le_abs_self B,abs_nonneg (U*V)])
    · exact t.trans (by linarith [le_abs_self r])
    · have e₁ : -2 ≤ (s x-1)/h := by linarith [ha.2,j.2.1]
      linarith [(le_div_iff₀ p).mp e₁]
    · have e₁ : (s x-1)/h ≤ 2 := by linarith [ha.1,j.2.2]
      linarith [(div_le_iff₀ p).mp e₁]
  have e := stripProbe_zero (not_and_or.mp j)
  exact ⟨by rw [e.1,abs_zero]; positivity,by rw [e.2,abs_zero]; positivity,fun _ => e⟩

end KacLandau.Appendix.Printed
end
