import KacLandau.HierarchyMollDrift

/-! # Renormalized identity and inequality for a localized solution

For the backward Landau operator the drift appearing after one spatial
integration by parts is the divergence of the diffusion matrix. The
tested equation below retains the nonnegative quadratic form and then
drops it for a convex truncation. The final inequality contains no
derivative of the solution.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F B : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {W Q g : ℝ × Config n → ℝ} {D : ι → ℝ × Config n → ℝ}

omit [Fintype ι] in
theorem drift_parts (p : Field T u) (d : Derivatives e T u D) (w : Probe e T W Q)
    (b : ∀ i, Coefficient (e i) (B i)) (β : Truncation) (i : ι) :
    Integrable (correction e B β W u D i) (space n T) ∧
      (∫ z, correction e B β W u D i z ∂space n T) = 0 := by
  let L (t : ℝ) (x : Config n) := B i t x * u t x
  let R := productDerivative (e i) (B i) u (D i)
  have a : MemLp (Function.uncurry L) 2 (space n T) :=
    Strong.bound_mul p.lp (b i).joint.aestronglyMeasurable (b i).bound.choose_spec
  have m : MemLp R 2 (space n T) := (b i).product_lp p (d.lp i)
  have j := d.factor_parts p w β i ((d.weak i).product p (d.lp i) (b i)) a m
  have x : Integrable (fun z => factorDir (e i) β W (Function.uncurry u) (D i) z *
      Function.uncurry L z) (space n T) :=
    (w.factorDir_lp β p.lp (d.lp i) i).integrable_mul a
  have y : Integrable (fun z => factor β W (Function.uncurry u) z * R z) (space n T) :=
    (w.factor_lp β p.lp).integrable_mul m
  exact ⟨x.add y,(integral_add x y).trans (eq_neg_iff_add_eq_zero.mp j)⟩

theorem testDiv_lp (s : ∀ i, SpatialProbe (e i) T (testFlux e A B W i)) :
    MemLp (testDiv e A B W) 2 (space n T) :=
  memLp_finsetSum Finset.univ (f := fun i => probeDir (e i) (testFlux e A B W i))
    fun i _ => (s i).first

def heat (β : Truncation) (A : ι → ι → ℝ → Config n → ℝ)
    (W : ℝ × Config n → ℝ) (u : ℝ → Config n → ℝ)
    (D : ι → ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  W z * β.second (Function.uncurry u z) * diffusionForm A D z

theorem Local.flux_pair (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j)) (d : Derivatives e T u D)
    (w : Probe e T W Q) (b : ∀ i, Coefficient (e i) (B i)) (β : Truncation) :
    let V := Function.uncurry u
    let R := fun z => factor β W V z * G z.1 z.2 +
      ∑ i, (factorDir (e i) β W V (D i) z * limitingFlux e A F u D i z -
        correction e B β W u D i z)
    Integrable R (space n T) ∧ (∫ z, R z ∂space n T) = -(∫ z, Q z * β.val (V z) ∂space n T) := by
  let V := Function.uncurry u
  let L (i : ι) (z : ℝ × Config n) := factorDir (e i) β W V (D i) z * limitingFlux e A F u D i z
  have j (i) : Integrable (L i) (space n T) :=
    (w.factorDir_lp β h.field.lp (d.lp i) i).integrable_mul
      (h.flux_strong c d.lp d.measurable d.weak i).limit
  have k := drift_parts h.field d w b β
  have r (i) : Integrable (fun z => L i z - correction e B β W u D i z) (space n T) :=
    (j i).sub (k i).1
  have a : Integrable (fun z => factor β W V z * G z.1 z.2) (space n T) :=
    (w.factor_lp β h.field.lp).integrable_mul h.scalar.lp
  have y := integrable_finsetSum Finset.univ fun i _ => r i
  refine ⟨a.add y,(integral_add a y).trans ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => r i),h.renormalized c d w β]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_sub (j i) (k i).1,(k i).2,sub_zero]

theorem tested_transfer (p : Field T u) (d : Derivatives e T u D)
    (s : ∀ i, SpatialProbe (e i) T (testFlux e A B W i)) (β : Truncation) :
    let L := fun z => ∑ i, testFlux e A B W i z * (β.first (u z.1 z.2) * D i z)
    Integrable L (space n T) ∧
    (∫ z, L z ∂space n T) = -(∫ z, testDiv e A B W z * β.val (Function.uncurry u z) ∂space n T) := by
  have y (i) : MemLp (fun z => β.first (u z.1 z.2) * D i z) 2 (space n T) :=
    Strong.bound_mul (d.lp i) (β.first_cont.comp_aestronglyMeasurable p.lp.aestronglyMeasurable)
      (fun _ => β.bound.choose_spec _)
  have j (i) : Integrable (fun z => testFlux e A B W i z * (β.first (u z.1 z.2) * D i z))
      (space n T) := (s i).lp.integrable_mul (y i)
  have k (i) : Integrable (fun z => probeDir (e i) (testFlux e A B W i) z *
      β.val (Function.uncurry u z)) (space n T) := (s i).first.integrable_mul (β.lp p.lp)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => j i),
    (integral_finsetSum Finset.univ (fun i _ => j i)).trans ?_⟩
  simp only [testDiv,Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => k i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (d.weak i).chain_parts p (d.lp i) (d.measurable i) (s i) β

theorem Local.identity (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j)) (d : Derivatives e T u D)
    (w : Probe e T W Q) (b : ∀ i, Coefficient (e i) (B i))
    (s : ∀ i, SpatialProbe (e i) T (testFlux e A B W i))
    (l : MemLp g 2 (space n T)) (r : ∀ᵐ z ∂space n T, OnProbe e A F B G u g W z)
    (β : Truncation) :
    Integrable (heat β A W u D) (space n T) ∧
      (∫ z, factor β W (Function.uncurry u) z * g z ∂space n T) +
        (∫ z, heat β A W u D z ∂space n T) =
      ∫ z, (testDiv e A B W z - Q z) * β.val (Function.uncurry u z) ∂space n T := by
  let V := Function.uncurry u
  let R := fun z => factor β W V z * G z.1 z.2 +
    ∑ i, (factorDir (e i) β W V (D i) z * limitingFlux e A F u D i z -
      correction e B β W u D i z)
  let L := fun z => ∑ i, testFlux e A B W i z * (β.first (u z.1 z.2) * D i z)
  let X := fun z => factor β W V z * g z
  have j : Integrable R (space n T) ∧
      (∫ z, R z ∂space n T) = -(∫ z, Q z * β.val (V z) ∂space n T) :=
    h.flux_pair c d w b β
  have k : Integrable L (space n T) ∧
      (∫ z, L z ∂space n T) = -(∫ z, testDiv e A B W z * β.val (V z) ∂space n T) :=
    tested_transfer h.field d s β
  have i : Integrable X (space n T) := (w.factor_lp β h.field.lp).integrable_mul l
  have y : (fun z => R z - (X z + L z)) =ᵐ[space n T] heat β A W u D := by
    filter_upwards [r] with z hz
    exact sub_eq_of_eq_add' (drift_cancel β D hz).symm
  have t : Integrable (heat β A W u D) (space n T) := (j.1.sub (i.add k.1)).congr y
  have m : Integrable (fun z => testDiv e A B W z * β.val (V z)) (space n T) :=
    (testDiv_lp s).integrable_mul (β.lp h.field.lp)
  have q : Integrable (fun z => Q z * β.val (V z)) (space n T) :=
    w.time_lp.integrable_mul (β.lp h.field.lp)
  refine ⟨t,?_⟩
  change (∫ z, X z ∂space n T) + (∫ z, heat β A W u D z ∂space n T) =
    ∫ z, (testDiv e A B W z - Q z) * β.val (V z) ∂space n T
  simp only [sub_mul,integral_sub m q]
  rw [← integral_congr_ae y,integral_sub (g := fun z => X z + L z) j.1 (i.add k.1),
    integral_add i k.1,j.2,k.2]
  ring

theorem Local.renormalized_inequality (h : Local e T κ C A F G u)
    (c : ∀ i j, Coefficient (e j) (A i j))
    (w : Probe e T W Q) (b : ∀ i, Coefficient (e i) (B i))
    (s : ∀ i, SpatialProbe (e i) T (testFlux e A B W i))
    (l : MemLp g 2 (space n T)) (r : ∀ᵐ z ∂space n T, OnProbe e A F B G u g W z)
    (β : Truncation) (convex : ∀ x, 0 ≤ β.second x)
    (pos : ∀ᵐ z ∂space n T, 0 ≤ W z) :
    (∫ z, W z * β.first (u z.1 z.2) * g z ∂space n T) ≤
      ∫ z, (testDiv e A B W z - Q z) * β.val (u z.1 z.2) ∂space n T := by
  obtain ⟨D,d⟩ := h.derivatives
  have e' : ∀ᵐ z ∂space n T, Elliptic κ (fun i j => A i j z.1) :=
    Measure.quasiMeasurePreserving_fst.ae h.elliptic
  have t : 0 ≤ ∫ z, heat β A W u D z ∂space n T := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [pos,e'] with z hz ez
    exact mul_nonneg (mul_nonneg hz (convex _)) ((mul_nonneg h.kp.le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (ez z.2 (fun i => D i z)))
  have j := (le_add_of_nonneg_right t).trans_eq (h.identity c d w b s l r β).2
  simpa only [factor,Function.uncurry,mul_comm (β.first _) (W _)] using j

end KacLandau.Hierarchy.Bridge.Moll
end
