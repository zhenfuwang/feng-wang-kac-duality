import KacLandau.HierarchyMollLandau

/-! # Spatial localization of the distributional Landau equation

The two commutators from multiplying by a spatial cutoff are
of zeroth and first divergence order. Their coefficients use no
derivatives of the unknown.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G χ ψ : Config n → ℝ} {A : ι → ι → Config n → ℝ}
    {F : ι → Config n → ℝ} {e : ι → Config n}

theorem dd_test (h : ContDiff ℝ 2 ψ) (p : HasCompactSupport ψ) (v w : Config n) :
    Continuous (dd v w ψ) ∧ HasCompactSupport (dd v w ψ) := by
  rw [show dd v w ψ = dir v (dir w ψ) from funext fun x => (dir_dir _ _ _ h).symm]
  exact ⟨(((dir_d w h).fderiv_right (m := 0) (by norm_num)).clm_apply
    contDiff_const).continuous,dir_compact v (dir_compact w p)⟩

theorem action_eq (e : ι → Config n) (h : ContDiff ℝ 2 ψ) (p : HasCompactSupport ψ)
    (a : ∀ i j, LocallyIntegrable (fun x => A i j x * u x) volume)
    (f : ∀ i, LocallyIntegrable (F i) volume) (g : LocallyIntegrable G volume) :
    action e A F G u ψ = ∫ x, G x * ψ x - ∑ i,
      ((∑ j, A i j x * u x * dd (e i) (e j) ψ x) + F i x * dir (e i) ψ x) := by
  have d (i j) : Integrable (fun x => A i j x * u x * dd (e i) (e j) ψ x) :=
    (a i j).integrable_smul_right_of_hasCompactSupport
      (dd_test h p _ _).1 (dd_test h p _ _).2
  have r (i) : Integrable (fun x => F i x * dir (e i) ψ x) :=
    (f i).integrable_smul_right_of_hasCompactSupport (dir_d _ h).continuous (dir_compact _ p)
  have l (i) := integrable_finsetSum Finset.univ fun j _ => d i j
  have o (i) : Integrable (fun x => (∑ j, A i j x * u x * dd (e i) (e j) ψ x) +
      F i x * dir (e i) ψ x) := (l i).add (r i)
  have m := integrable_finsetSum Finset.univ fun i _ => o i
  have k : Integrable (fun x => G x * ψ x) :=
    g.integrable_smul_right_of_hasCompactSupport h.continuous p
  rw [integral_sub k m,integral_finsetSum _ (fun i _ => o i)]
  simp only [action,integral_add (l _) (r _),integral_finsetSum _ (fun j _ => d _ j)]

def edge (e : ι → Config n) (A : ι → ι → Config n → ℝ)
    (χ u : Config n → ℝ) (i : ι) (x : Config n) :=
  ∑ j, (dir (e j) χ x * (A i j x * u x) + dir (e j) χ x * (A j i x * u x))

def interior (e : ι → Config n) (A : ι → ι → Config n → ℝ)
    (χ G u : Config n → ℝ) (x : Config n) :=
  χ x * G x - ∑ i, ∑ j, dd (e i) (e j) χ x * (A i j x * u x)

theorem cut_integrable (e : ι → Config n) (h : ContDiff ℝ 2 χ) (p : HasCompactSupport χ)
    (a : ∀ i j, LocallyIntegrable (fun x => A i j x * u x) volume)
    (g : LocallyIntegrable G volume) :
    (∀ i j, Integrable (fun x => A i j x * (χ x * u x))) ∧
    (∀ i, Integrable (edge e A χ u i)) ∧ Integrable (interior e A χ G u) := by
  have d (k i j) : Integrable (fun x => dir (e k) χ x * (A i j x * u x)) :=
    (a i j).integrable_smul_left_of_hasCompactSupport (dir_d _ h).continuous (dir_compact _ p)
  refine ⟨fun i j => ?_,fun i => integrable_finsetSum Finset.univ fun j _ =>
    (d j i j).add (d j j i),?_⟩
  · simp only [mul_left_comm (A i j _) (χ _)]
    exact (a i j).integrable_smul_left_of_hasCompactSupport h.continuous p
  exact (g.integrable_smul_left_of_hasCompactSupport h.continuous p).sub
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (a i j).integrable_smul_left_of_hasCompactSupport (dd_test h p _ _).1 (dd_test h p _ _).2)

theorem action_cut (e : ι → Config n) (d : ContDiff ℝ 2 χ) (k : HasCompactSupport χ)
    (h : ContDiff ℝ 2 ψ) (p : HasCompactSupport ψ)
    (a : ∀ i j, LocallyIntegrable (fun x => A i j x * u x) volume)
    (g : LocallyIntegrable G volume) :
    action e A 0 G u (fun x => χ x * ψ x) =
      action e A (edge e A χ u) (interior e A χ G u) (fun x => χ x * u x) ψ := by
  obtain ⟨r,s,t⟩ := cut_integrable e d k a g
  rw [action_eq (F := 0) e (d.mul h) k.mul_right a (fun _ => integrable_zero _ _ _ |>.locallyIntegrable) g,
    action_eq e h p (fun i j => (r i j).locallyIntegrable)
      (fun i => (s i).locallyIntegrable) t.locallyIntegrable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have flip : (∑ i, ∑ j, dir (e j) χ x * (A j i x * u x) * dir (e i) ψ x) =
      ∑ i, ∑ j, dir (e i) χ x * (A i j x * u x) * dir (e j) ψ x := Finset.sum_comm
  simp only [edge,interior,dd_mul _ _ _ d h,Pi.zero_apply,zero_mul,add_zero,sub_mul,
    Finset.sum_mul,add_mul,mul_add,Finset.sum_add_distrib,flip]
  simp only [mul_comm,mul_assoc,mul_left_comm]
  ring

end KacLandau.Hierarchy.Bridge.Moll
end
