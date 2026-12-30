import KacLandau.ParabolicSpaceInterpolation

/-! # Initial traces of density, generator and first spatial derivatives -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {W : ℕ → ℝ → Space (Config n)} {t M : ℝ} {F : ℝ → PDF (Config n)}
    {D : (Config n → ℝ) → Config n → ℝ}

variable {P : PDF (Config n)} {S : Scheme (Config n)} {s : Scheme.Start P M}
    {r : S.Reversible} {x : Config n}

theorem poly_smooth {L : Generator (Config n)} (d : CoreTest u) (c : Core L) (k : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (polynomial L u k)) := by
  unfold Function.uncurry polynomial poly
  refine ContDiff.sum fun i _ => ?_
  exact ((contDiff_fst.pow i).div_const (i.factorial:ℝ)).mul
    ((d.iter c i).smooth.comp contDiff_snd)

theorem initial_jet (c : SmoothRate γ ε χ n)
    (b : ∀ x, P x ≤ M) (dp : ContDiff ℝ ∞ P.val) (m k : ℕ) :
    ∃ (g : Z n → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ 1 g ∧
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Config n → ℝ, Continuous u →
       Reverse (regularized γ ε χ n) P t u →
       ∀ x, shellCut m =ᶠ[𝓝 x] (fun _ : Config n => 1) →
       |u x - g (t,x)| ≤ C * t^(k+2)) ∧
      ∀ x, shellCut m =ᶠ[𝓝 x] (fun _ : Config n => 1) →
        g (0,x) = P x ∧ dir (1,0) g (0,x) = regularized γ ε χ n P.val x ∧
        ∀ a, dir (0,a) g (0,x) = dir a P.val x := by
  let L := regularized γ ε χ n
  let f (y) := shellCut m y * P y
  let g := Function.uncurry (polynomial L f (k+2))
  have q : CoreTest f := ⟨(shell_test _ _).smooth.mul dp,(shellCut_support _).mul_right⟩
  have d : ContDiff ℝ 1 g := (poly_smooth q (smooth_core c) _).of_le (by simp)
  obtain ⟨C,p,h⟩ := short_time c b dp m (k+1)
  refine ⟨g,C,p,d,h,fun x hx => ?_⟩
  have y (v) : g (0,v) = f v := by simp only [g,Function.uncurry,polynomial,
    poly_zero,Function.iterate_zero_apply]
  have e : f =ᶠ[𝓝 x] P.val := by
    filter_upwards [hx] with w hw
    unfold f
    rw [hw,one_mul]
  refine ⟨(y x).trans e.eq_of_nhds,?_,fun a => ?_⟩
  · have d1 := slide_deriv d (0,x) (1,0) 0
    simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,zero_add,add_zero] at d1
    have d2 : HasDerivAt (fun t => g (t,x)) (L f x) 0 := by
      have l := poly_deriv (k+1) (fun i => L^[i] f x) 0
      rw [poly_zero] at l
      exact l
    exact (d1.unique d2).trans (germ_operator γ ε χ e).eq_of_nhds
  have d1 := slide_deriv d (0,x) (0,a) 0
  simp only [Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul,mul_zero,add_zero,
    zero_smul,y] at d1
  have j := ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  rw [one_smul] at j
  have d2 := (q.diff _).hasFDerivAt.comp_hasDerivAt 0 j
  simp only [zero_smul,add_zero] at d2
  exact (d1.unique d2).trans (congrArg (fun z : Config n →L[ℝ] ℝ => z a) e.fderiv_eq)

variable (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (pw : Powers (regularized γ ε χ n) W) (h : Strong M F W)
    (b : ∀ x, P x ≤ M) (dp : ContDiff ℝ ∞ P.val)
    (rev : ∀ t > 0, Reverse (regularized γ ε χ n) P t (stateValue W 0 t))
include p c nn pw b dp rev

theorem initial_value (x : Config n) :
    Tendsto (fun z : Z n => stateValue W 0 z.1 z.2) (here x) (𝓝 (P x)) := by
  obtain ⟨m,l⟩ := shell_near x
  obtain ⟨g,C,_,d,y,e⟩ := initial_jet c b dp m 0
  rw [← (e x l).1]
  exact close_value l (show 0 < 0+2 from by omega) d.continuous fun t ht =>
    y t ht _ (spatial_smooth p c nn pw ht.1 _).continuous (rev _ ht.1)

include h

theorem initial_generator (x : Config n) :
    Tendsto (fun z : Z n => stateValue W 1 z.1 z.2) (here x)
      (𝓝 (regularized γ ε χ n P.val x)) := by
  obtain ⟨m,l⟩ := shell_near x
  obtain ⟨g,C,cp,d,y,e⟩ := initial_jet c b dp m (depth n+2)
  obtain ⟨A,ap,lim⟩ := Differential.growth p c nn pw h (Differential.identity _) 2 m
  rw [← (e x l).2.1]
  refine close_derivative (f := fun z => stateValue W 0 z.1 z.2)
    (w := fun z => stateValue W 2 z.1 z.2) l (depth n+2) (1,0) ⟨zero_le_one,le_rfl⟩
    ap cp d ?_ lim fun t ht =>
    y t ht _ (spatial_smooth p c nn pw ht.1 _).continuous (rev _ ht.1)
  intro z s hs
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,smul_eq_mul,
    mul_one,add_zero] at hs ⊢
  have h' (r) : HasDerivAt (fun t => stateValue W r (z.1+t) z.2)
      (stateValue W (r+1) (z.1+s) z.2) s :=
    (Differential.positive p c nn pw h (Differential.identity _) r hs z.2).2.comp_const_add _
  exact ⟨h' 0,h' 1⟩

theorem initial_gradient (x a : Config n) :
    Tendsto (fun z : Z n => dir a (stateValue W 0 z.1) z.2) (here x)
      (𝓝 (dir a P.val x)) := by
  obtain ⟨m,l⟩ := shell_near x
  obtain ⟨g,C,cp,d,y,e⟩ := initial_jet c b dp m (depth n)
  obtain ⟨A,ap,lim⟩ := Differential.growth p c nn pw h (Differential.second a a) 0 m
  rw [← (e x l).2.2]
  refine close_derivative (f := fun z => stateValue W 0 z.1 z.2)
    (w := fun z => dir a (dir a (stateValue W 0 z.1)) z.2) l (depth n) (0,a) ⟨le_rfl,zero_le_one⟩
    ap cp d ?_ lim fun t ht =>
    y t ht _ (spatial_smooth p c nn pw ht.1 _).continuous (rev _ ht.1)
  intro z s hs
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_zero,add_zero] at hs ⊢
  have d (u : Config n → ℝ) (h : ContDiff ℝ ∞ u) :
      HasDerivAt (fun t => u (z.2 + t • a)) (dir a u (z.2+s • a)) s := by
    have q := ((hasDerivAt_id' s).smul_const a).const_add z.2
    rw [one_smul] at q
    exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s q
  have v := spatial_smooth p c nn pw hs 0
  exact ⟨d _ v,d _ (dir_smooth _ v)⟩

end KacLandau.Parabolic.Interior
end
