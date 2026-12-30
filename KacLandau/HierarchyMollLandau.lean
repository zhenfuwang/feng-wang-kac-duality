import KacLandau.HierarchyMollIdentity

/-! # The renormalized inequality for the Landau drift

For B equal to the row divergence of A, the divergence of the test flux
simplifies to the Hessian contraction minus the divergence of B times
the test. The result applies also when the cut-off equation agrees with
the Landau equation only on the probe.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F B : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {W Q g X : ℝ × Config n → ℝ} {v : Config n}

theorem SpatialProbe.product {a : ℝ → Config n → ℝ}
    (p : SpatialProbe v T X) (c : Coefficient v a) :
    SpatialProbe v T (fun z => a z.1 z.2 * X z) := by
  refine ⟨fun t => (c.smooth t).mul (p.smooth t),fun t => (p.compact t).mul_left,
    Strong.bound_mul p.lp c.joint.aestronglyMeasurable c.bound.choose_spec,?_⟩
  have r := Strong.bound_mul p.first c.joint.aestronglyMeasurable c.bound.choose_spec
  have s := Strong.bound_mul p.lp c.derivative.aestronglyMeasurable c.first.choose_spec
  refine (r.add s).ae_eq (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply,Function.uncurry,partialAt,probeDir,dir_mul _ _
    ((c.smooth _).differentiable one_ne_zero) ((p.smooth _).differentiable one_ne_zero)]
  ring

theorem SpatialProbe.sub {Y : ℝ × Config n → ℝ}
    (p : SpatialProbe v T X) (q : SpatialProbe v T Y) :
    SpatialProbe v T (fun z => X z - Y z) := by
  refine ⟨fun t => (p.smooth t).sub (q.smooth t),fun t => (p.compact t).sub (q.compact t),
    p.lp.sub q.lp,(p.first.sub q.first).ae_eq (ae_of_all _ fun z => ?_)⟩
  simp only [Pi.sub_apply,probeDir,dir,fderiv_fun_sub
    ((p.smooth _).differentiable one_ne_zero _) ((q.smooth _).differentiable one_ne_zero _),
    _root_.sub_apply]

omit [Fintype ι] in
theorem SpatialProbe.sum {Y : ι → ℝ × Config n → ℝ}
    (s : Finset ι) (p : ∀ i, SpatialProbe v T (Y i)) :
    SpatialProbe v T (fun z => ∑ i ∈ s, Y i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => contDiff_const, fun _ => HasCompactSupport.zero,MemLp.zero,?_⟩
    refine (MemLp.zero (p := 2) (μ := space n T) (ε := ℝ)).ae_eq (ae_of_all _ fun z => ?_)
    simp [probeDir,dir]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨fun t => ((p i).smooth t).add (ih.smooth t),
      fun t => ((p i).compact t).add (ih.compact t),
      (p i).lp.add ih.lp,((p i).first.add ih.first).ae_eq (ae_of_all _ fun z => ?_)⟩
    exact (dir_add v _ (((p i).smooth z.1).differentiable one_ne_zero)
      ((ih.smooth z.1).differentiable one_ne_zero)).symm

structure Second (e : ι → Config n) (T : ℝ) (W : ℝ × Config n → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ 2 (fun x => W (t,x))
  lp : ∀ i j, MemLp (probeDir (e j) (probeDir (e i) W)) 2 (space n T)

set_option maxHeartbeats 800000 in
theorem Probe.test_flux (p : Probe e T W Q) (r : Second e T W)
    (a : ∀ i j, Coefficient (e j) (A i j)) (b : ∀ i, Coefficient (e i) (B i)) (j : ι) :
    SpatialProbe (e j) T (testFlux e A B W j) := by
  have k (i) : SpatialProbe (e j) T (probeDir (e i) W) :=
    ⟨fun t => dir_d (e i) (r.smooth t),fun t => dir_compact (e i) (p.compact t),
      p.first i,r.lp i j⟩
  have q : SpatialProbe (e j) T W := ⟨p.smooth,p.compact,p.space_lp,p.first j⟩
  exact (SpatialProbe.sum Finset.univ fun i => (k i).product (a i j)).sub (q.product (b j))

def hessTest (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (W : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  ∑ i, ∑ j, A i j z.1 z.2 * dd (e j) (e i) (fun x => W (z.1,x)) z.2

def divB (e : ι → Config n) (B : ι → ℝ → Config n → ℝ) (z : ℝ × Config n) :=
  ∑ i, partialAt (e i) (B i) z

theorem testDiv_expansion (r : Second e T W)
    (a : ∀ i j, Coefficient (e j) (A i j)) (b : ∀ i, Coefficient (e i) (B i))
    (z : ℝ × Config n)
    (drift : ∀ i, probeDir (e i) W z ≠ 0 → (∑ j, partialAt (e j) (A i j) z) = B i z.1 z.2) :
    testDiv e A B W z = hessTest e A W z - W z * divB e B z := by
  let t := z.1
  let ψ := fun x => W (t,x)
  let L (j i : ι) (x : Config n) := A i j t x * dir (e i) ψ x
  have h := r.smooth t
  have d (j i) : Differentiable ℝ (L j i) :=
    ((a i j).smooth t).differentiable one_ne_zero |>.fun_mul
      ((dir_d _ h).differentiable one_ne_zero)
  have k (j) : probeDir (e j) (testFlux e A B W j) z =
      (∑ i, (A i j t z.2 * dd (e j) (e i) ψ z.2 +
        probeDir (e i) W z * partialAt (e j) (A i j) z)) -
      (B j t z.2 * probeDir (e j) W z + W z * partialAt (e j) (B j) z) := by
    have m : DifferentiableAt ℝ (fun x => ∑ i, L j i x) z.2 :=
      DifferentiableAt.fun_sum fun i _ => d j i _
    have f := ((b j).smooth t).differentiable one_ne_zero
    have g := h.differentiable (by decide)
    change dir (e j) (fun x => (∑ i, L j i x) - B j t x * ψ x) z.2 = _
    have eq : dir (e j) (fun x => (∑ i, L j i x) - B j t x * ψ x) z.2 =
        (∑ i, dir (e j) (L j i) z.2) - dir (e j) (fun x => B j t x * ψ x) z.2 := by
      unfold dir
      rw [fderiv_fun_sub m ((f.fun_mul g) z.2),fderiv_fun_sum (A := L j) (fun i _ => d j i _),
        _root_.sub_apply,_root_.sum_apply]
    rw [eq,dir_mul _ _ f g]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
    unfold L
    rw [dir_mul _ _ (((a i j).smooth t).differentiable one_ne_zero)
      ((dir_d _ h).differentiable one_ne_zero),dir_dir _ _ _ h]
  have q (i) : probeDir (e i) W z * (∑ j, partialAt (e j) (A i j) z) =
      B i t z.2 * probeDir (e i) W z := by
    by_cases y : probeDir (e i) W z = 0
    · simp [y]
    rw [drift i y,mul_comm]
  have dsum : (∑ j, ∑ i, probeDir (e i) W z * partialAt (e j) (A i j) z) =
      ∑ i, B i t z.2 * probeDir (e i) W z := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,q]
  simp only [testDiv,k,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,dsum]
  rw [Finset.sum_comm]
  unfold divB hessTest
  change _ = (∑ i, ∑ j, A i j t z.2 * dd (e j) (e i) ψ z.2) - _
  ring

theorem Local.landau_inequality (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j))
    (w : Probe e T W Q) (r : Second e T W) (b : ∀ i, Coefficient (e i) (B i))
    (l : MemLp g 2 (space n T))
    (drift : ∀ᵐ z ∂space n T, ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 →
      (∑ j, partialAt (e j) (A i j) z) = B i z.1 z.2)
    (f : ∀ᵐ z ∂space n T, ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 → F i z.1 z.2 = 0)
    (src : ∀ᵐ z ∂space n T, W z ≠ 0 → G z.1 z.2 = g z + divB e B z * u z.1 z.2)
    (β : Truncation) (convex : ∀ x, 0 ≤ β.second x) (pos : ∀ᵐ z ∂space n T, 0 ≤ W z) :
    (∫ z, W z * β.first (u z.1 z.2) * g z ∂space n T) ≤
      ∫ z, (hessTest e A W z - W z * divB e B z - Q z) * β.val (u z.1 z.2) ∂space n T := by
  have hloc : ∀ᵐ z ∂space n T, OnProbe e A F B G u g W z := by
    filter_upwards [drift,f,src] with z dz fz sz
    exact onProbe_of_div z dz fz sz
  refine (h.renormalized_inequality c w b (w.test_flux r c b) l hloc β convex pos).trans_eq
    (integral_congr_ae ?_)
  filter_upwards [drift] with z dz
  simp only [testDiv_expansion r c b z (fun i hi => dz i (.inr hi))]

end KacLandau.Hierarchy.Bridge.Moll
end
