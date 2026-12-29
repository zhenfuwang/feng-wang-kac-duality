import KacLandau.EntropyRootNorm

/-!
# Appendix A. The angular square-root formula for nonsmooth weak solutions

The fields constructed here are distributional derivatives of the square
root of the density, with respect to volume, on the whole configuration
space. They are locally integrable, vanish on vacuum and have finite
collision-weighted square integral. The factor four converts their energy
to the entropy production. No joint representative in time and space is
needed to integrate this energy.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ T : ℝ} {g : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem local_int (lo : -3 ≤ γ) (hi : γ ≤ 1) (v : ScoreSpace g) (l : Label n) :
    LocallyIntegrable (direction γ g v l) := by
  intro x
  obtain ⟨k,hk⟩ := exists_nat_gt (energy x)
  have j := direction_test lo hi v l (shellCut_smooth k).continuous (shellCut_support k)
  refine ⟨{y | energy y ≤ k},energy_cont.continuousAt.eventually (ge_mem_nhds hk),?_⟩
  refine j.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_le energy_cont.measurable
    (measurable_const (a := (k:ℝ))))] with y hy
  have h : shellCut k y = 1 := by
    apply (shellBump k).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (energy_nn _)]
    exact le_trans hy (le_add_of_nonneg_right zero_le_one)
  exact (congrArg (direction γ g v l y * ·) h).trans (mul_one _)

/-- Weak collision derivatives indexed by the two particles and the two
coordinate axes of the infinitesimal rotation. -/
structure AngularRoot (γ : ℝ) (g : PDF (Config n)) (D : Label n → Config n → ℝ) : Prop where
  local_int : ∀ l, LocallyIntegrable (D l)
  weak : ∀ l, WeakAngular l (fun x => √(g x)) (D l)
  vacuum : ∀ l x, g x = 0 → D l x = 0
  diagonal : ∀ l x, rel l x = 0 → D l x = 0
  finite : ∀ l, Integrable (fun x => fullRate γ l x * (D l x)^2)

theorem angular_root (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {v : ScoreSpace g} (w : WeakScore γ g v) :
    AngularRoot γ g (direction γ g v) :=
  ⟨local_int lo hi v,fun l => directional l lo hi w,
    fun l x a => by simp [direction,a],fun l x a => by simp [direction,inverse,a],
    fun l => energy_int v l γ⟩

theorem root_from_score (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T)
    (c : PairContinuous T G) (v : ∀ s, ScoreSpace (G s))
    (h : ∀ᵐ s ∂volume.restrict (Ioc 0 T), WeakScore γ (G s) (v s))
    (i : IntegrableOn (fun s => ‖v s‖^2) (Ioc 0 T))
    (e : ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, ‖v s‖^2) = dissipation γ G t) :
    ∃ D : ℝ → Label n → Config n → ℝ,
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), AngularRoot γ (G s) (D s)) ∧
      IntegrableOn (fun s => production γ (D s)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, production γ (D s)) = dissipation γ G t := by
  have a : Cut Appendix.cutoffProfile := ⟨Appendix.profile_truncation,
    Appendix.profile_smooth.continuous,fun r l _ => Appendix.profile_zero r l⟩
  have b : BddAbove (⋃ k, costs γ G T k) := by
    refine ⟨dissipation γ G T,fun y hy => ?_⟩
    obtain ⟨k,u,z,rfl⟩ := mem_iUnion.mp hy
    have q : Step γ k u := z
    rw [← e T (right_mem_Icc.mpr p)]
    exact integral_mono_ae ((q.integrable a c).mono_set Ioc_subset_Icc_self) i
      (h.mono fun _ hs => q.score_bound hs a)
  obtain ⟨u,w,j,_,z⟩ := weak_scores a c b
  let D (s) := direction γ (G s) (u s)
  have r : (fun s => production γ (D s)) =ᵐ[volume.restrict (Ioc 0 T)] fun s => ‖u s‖^2 :=
    (w.and z).mono fun s hs => minimal_eq (u s) hs.1 hs.2
  refine ⟨D,w.mono (fun _ hs => angular_root lo hi hs),j.congr r.symm,fun t ht => ?_⟩
  have q : PairContinuous t G := fun φ j => (c φ j).mono (Icc_subset_Icc_right ht.2)
  have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub r)]
  refine le_antisymm (le_trans ?_ (e t ht).le)
    (minimal_score a q (ae_restrict_of_ae_restrict_of_subset sub w) (j.mono_set sub))
  exact integral_mono_ae (j.mono_set sub) (i.mono_set sub)
    (ae_restrict_of_ae_restrict_of_subset sub ((z.and h).mono fun _ hs => hs.1 _ hs.2))

end KacLandau.Barrier.Entropy.Root

namespace KacLandau.Appendix
open Barrier Barrier.Entropy

/-- The viscosity limit admits genuine weak angular derivatives of its
square root. Their weighted energy gives the exact variational term in
the entropy inequality on every initial time interval. -/
theorem weak_root_solution {γ T M : ℝ} {n : ℕ} {P : PDF Velocity}
    (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (ip : Integrable kinetic P.prob)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (G : ℝ → PDF (Config n)) (D : ℝ → Label n → Config n → ℝ),
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧ G 0 = P.tensor n ∧
      PairContinuous T G ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), Root.AngularRoot γ (G s) (D s)) ∧
      IntegrableOn (fun s => Root.production γ (D s)) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, (∫ s in Ioc 0 t, Root.production γ (D s)) = dissipation γ G t ∧
        (G t).entropy + (∫ s in Ioc 0 t, Root.production γ (D s)) ≤ n * P.entropy := by
  obtain ⟨G,v,w,z,c,h,i,e⟩ := weak_score_solution sol lo hi p ip m b
  obtain ⟨D,d,j,a⟩ := Root.root_from_score lo hi p c v h i (fun t ht => (e t ht).1)
  refine ⟨G,D,w,z,c,d,j,fun t ht => ⟨a t ht,?_⟩⟩
  rw [a t ht,← (e t ht).1]
  exact (e t ht).2

end KacLandau.Appendix
end
