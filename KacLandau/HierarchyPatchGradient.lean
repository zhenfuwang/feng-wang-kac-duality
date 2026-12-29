import KacLandau.HierarchyPatchEstimate

/-! # Finiteness of the projected diffusion form

At one time the finite linear combinations of reciprocal tensor tests
have bounded derivatives. Integrability of the diffusion coefficient
against the pair law then suffices at every slot.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Bridge

variable {γ δ T t M L : ℝ} {n m : ℕ} {f : Curve} {a : ScalarField} {v : Levels}
    {P : PDF Velocity}

theorem pair_diffusion (s : Slice γ M L P) (i j : Axis) :
    Integrable (fun z : Velocity × Velocity => diffusion γ (z.1-z.2) i j) (P.prob.prod P.prob) := by
  have l : -2 ≤ 2*γ+4 := by linarith [s.lo]
  have r : 2*γ+4 ≤ 6 := by linarith [s.hi]
  have k := r.trans (momentOrder_ge γ)
  let g (z : Velocity × Velocity) := pairPower γ (z.1-z.2)
  have u : Measurable g := (pairPower_meas γ).comp (measurable_fst.sub measurable_snd)
  have y := (prod_bound (ν := P.prob) u.aestronglyMeasurable (fun _ => pairPower_nn _ _)
    ((s.lower_int k).const_mul (powerConst M L)) (ae_of_all _ (s.power l r))).1
  have d : Measurable (fun z : Velocity × Velocity => diffusion γ (z.1-z.2) i j) :=
    (diffusion_meas _ _ _).comp (measurable_fst.sub measurable_snd)
  have e := (y.const_mul 4).mono_nonneg ((d.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => diffusion_sq _ _ _ _)
  exact ((memLp_two_iff_integrable_sq d.aestronglyMeasurable).mpr e).integrable (by norm_num)

theorem slot_finite (s : Slice γ M L P) (G : Velocity → Config n → Vec)
    (u : ∀ j, Measurable (fun z : Velocity × Config n => G z.1 z.2 j))
    (b : ∀ j, ∃ C, ∀ w x, ‖G w x j‖ ≤ C) :
    Integrable (gradientDensity γ G) ((P.prob.prod P.prob).prod (law n P.prob)) := by
  let X := (Velocity × Velocity) × Config n
  let D (z : X) := diffusion γ (z.1.1-z.1.2)
  have j (r : X → Velocity) (h : Measurable r) :
      Integrable (fun z : X => form (D z) (G (r z) z.2) (G z.1.1 z.2))
        ((P.prob.prod P.prob).prod (law n P.prob)) := by
    unfold form contract outer
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
    obtain ⟨A,ha⟩ := b i
    obtain ⟨B,hb⟩ := b k
    have c := (u i).comp (h.prodMk (measurable_snd (α := Velocity × Velocity)))
    have m : Measurable (fun z : X => (z.1.1,z.2)) := by fun_prop
    have e := (u k).comp m
    refine ((pair_diffusion s i k).comp_fst (law n P.prob)).mul_bdd
      (c.mul e).aestronglyMeasurable (c := A*B) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha 0 0))
  exact (j _ (measurable_fst.comp measurable_fst)).sub (j _ (measurable_snd.comp measurable_fst))

theorem bounded_gradient_finite (s : Slice γ M L P) {w : Config n → ℝ}
    (d : ContDiff ℝ 2 w) {C : ℝ} (b : ∀ x, ‖fderiv ℝ w x‖ ≤ C) :
    FiniteGradient γ P.prob (spatialGradient w) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i).symm
    refine slot_finite s _ (fun j => ?_) (fun j => ?_)
    · exact (dir_d (Pi.single i (basis j) : Config (n+1)) d).continuous.measurable.comp e.measurable
    let z : Config (n+1) := Pi.single i (basis j)
    exact ⟨C * ‖z‖,fun y x =>
      ((fderiv ℝ w (e (y,x))).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))⟩

theorem Window.jet (w : Window f δ T n) (h : Regular f a) (dp : 0 < δ) (ht : t ∈ Icc δ T) :
    ∃ A, ∀ x, JetBound (w.test t) x A := by
  obtain ⟨C,_,c⟩ := prefix_product_jet w.g w.profile le_rfl
  obtain ⟨B,b⟩ := prefix_tensor_jet h dp T (n := n) le_rfl
  exact ⟨quotientBound C B w.L,fun x =>
    quotient_jet (c x) (b t ht x) w.positive (w.lower t ht)⟩

theorem Frame.finite (F : Frame γ δ T f a v n m) (b : Fin m → ℝ → ℝ)
    (h : Regular f a) (ht : t ∈ Icc δ T) (s : Slice γ M L (f t)) :
    FiniteGradient γ (f t).prob (spatialGradient (F.sol b t)) := by
  choose A j using fun i => (F.u i).jet h F.positive ht
  have d (i) := (j i 0).smooth
  let H (i : Fin m) (x : Config n) := b i t * (F.u i).test t x
  have c (i) : ContDiff ℝ 2 (H i) := contDiff_const.mul (d i)
  refine bounded_gradient_finite s (ContDiff.sum (s := Finset.univ) (f := H) (fun i _ => c i))
    (C := ∑ i, ‖b i t‖ * A i) (fun x => ?_)
  change ‖fderiv ℝ (fun y => ∑ i, H i y) x‖ ≤ _
  rw [fderiv_fun_sum (A := H) (fun i _ => (c i).differentiable (by decide) x)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold H
  rw [fderiv_const_mul ((d i).differentiable (by decide) x),norm_smul]
  exact mul_le_mul_of_nonneg_left (j i x).norm₁ (norm_nonneg _)

end KacLandau.Hierarchy.Bridge
end
