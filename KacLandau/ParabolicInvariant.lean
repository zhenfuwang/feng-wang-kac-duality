import KacLandau.ParabolicTrace
import KacLandau.SDEInvariants

/-!
# Unconditional classical solutions for collision-invariant initial data

Heat convolution commutes with simultaneous rotations of the two particles.
Consequently the entire angular operator vanishes throughout the evolution
of invariant initial data. The construction also covers the single-particle
case for arbitrary initial data.
-/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology ContDiff
namespace KacLandau.Barrier.Heat
open Entropy

variable {n : ℕ} {d t ε γ T M : ℝ} {f g : Config n → ℝ}

variable {χ : ℝ → ℝ}

theorem invariant (h : SDE.Invariant f) (i : Integrable f) (d : ℝ) (p : 0 ≤ d) :
    SDE.Invariant (heat d f) := by
  rcases p.eq_or_lt with e|e
  · subst d; rwa [show heat 0 f = f from funext (heat_zero f)]
  intro l s x
  rw [convolution e,convolution e]
  have a : MeasurePreserving (hit l s) := collide_mp _ _ _ _ _
  have b : Integrable (fun z => f z * K d (hit l s x - z)) :=
    spread_int i (K_smooth _).continuous (K_le e) _
  rw [← mp_int a b]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  have v : hit l s x - hit l s z = hit l s (x-z) :=
    (map_sub (collisionEquiv l.1 l.2.1 l.2.2.1 l.2.2.2 s) x z).symm
  rw [h l s z,v,K_form,K_form,scale_hit_energy]

theorem generator (h : SDE.Invariant f) (i : Integrable f) (c : ContDiff ℝ 2 f)
    (γ ε : ℝ) (χ : ℝ → ℝ) (d : ℝ) (p : 0 ≤ d) (x : Config n) :
    regularized γ ε χ n (heat d f) x = ε * laplacian (heat d f) x := by
  have y : ContDiff ℝ 2 (heat d f) := by
    rcases p.eq_or_lt with e|e
    · subst d; rwa [show heat 0 f = f from funext (heat_zero f)]
    exact smooth e i
  have e (l : Label n) : orbit l (heat d f) x = fun _ => heat d f x :=
    funext fun s => invariant h i _ p l s x
  rw [regularized_angular _ _ _ y]
  simp only [angular,e,deriv_const',mul_zero,zero_div,Finset.sum_const_zero,zero_add]

def evolve (ε : ℝ) (f : Config n → ℝ) (t : ℝ) := heat (2*ε*t) f

theorem evolve_zero (ε : ℝ) (f : Config n → ℝ) : evolve ε f 0 = f := by
  simp only [evolve,mul_zero,show heat 0 f = f from funext (heat_zero f)]

theorem evolve_classical (p : 0 < ε) (h : SDE.Invariant f) (i : Integrable f)
    (c : ContDiff ℝ 2 f) (b : ∀ x, |f x| ≤ M) (γ T : ℝ) (χ : ℝ → ℝ) :
    ClassicalSolution γ ε χ T (evolve ε f) := by
  refine ⟨((heat_cont c.continuous b).comp (f := fun u : ℝ × Config n =>
    (2*ε*u.1,u.2)) (by fun_prop)).continuousOn,
    ⟨M,fun _ _ x => heat_bound b _ x⟩,fun t ht => smooth (by have := ht.1; positivity) i,?_⟩
  intro t ht x
  rw [evolve,generator h i c _ _ _ _ (by have := ht.1; positivity)]
  exact heat_dt p ht.1 i x

theorem evolve_generator_cont (p : 0 < ε) (h : SDE.Invariant f) (i : Integrable f)
    (c : ContDiff ℝ 2 f) (γ T : ℝ) (χ : ℝ → ℝ) :
    ContinuousOn (fun u : ℝ × Config n => regularized γ ε χ n (evolve ε f u.1) u.2)
      (Icc 0 T ×ˢ univ) := by
  have m : MapsTo (fun u : ℝ × Config n => (2*ε*u.1,u.2)) (Icc 0 T ×ˢ univ) (Ici 0 ×ˢ univ) :=
    fun u hu => ⟨mul_nonneg (by positivity) hu.1.1,mem_univ _⟩
  refine (continuousOn_const (c := ε) |>.mul
    ((lap_cont c i).comp (by fun_prop) m)).congr fun u hu => ?_
  exact generator h i c γ ε χ _ (m hu).1 _

end KacLandau.Barrier.Heat

namespace KacLandau.Appendix
open Barrier

/-- In arbitrary dimension a bounded, smooth probability density invariant
under every binary collision evolves by the explicit heat convolution. -/
theorem classical_invariant {n : ℕ} (γ T : ℝ) {ε : ℝ} (p : 0 < ε)
    {P : PDF (Config n)} (h : SDE.Invariant P.val)
    (d : ContDiff ℝ 2 P.val) {M : ℝ} (b : ∀ x, P x ≤ M) :
    ∃ F : ℝ → Config n → ℝ, ClassicalSolution γ ε cutoffProfile T F ∧
      F 0 = P.val ∧ ContinuousOn (fun u : ℝ × Config n =>
        regularized γ ε cutoffProfile n (F u.1) u.2) (Icc 0 T ×ˢ univ) :=
  ⟨Heat.evolve ε P.val,Heat.evolve_classical p h P.int d
      (fun x => (abs_of_nonneg (P.nonneg x)).le.trans (b x)) _ _ _,
    Heat.evolve_zero _ _,Heat.evolve_generator_cont p h P.int d _ _ _⟩

theorem classical_small (γ T : ℝ) {n : ℕ} (small : n ≤ 1) :
    ClassicalSolvability γ T n := by
  intro ε p P d g
  obtain ⟨_,C,_,r⟩ := g
  have a : SDE.Invariant P.val := by
    intro l s x
    have b : l.1 = l.2.1 := by apply Fin.ext; omega
    simp [hit,collide,b]
  have b (x : Config n) : P x ≤ C * Equilibrium.cap ^ n := by
    have v := (P.nonneg x).trans (r x).2
    have c : 0 ≤ C := nonneg_of_mul_nonneg_left v (by
      rw [PDF.tensor_apply]
      exact Finset.prod_pos fun _ _ => maxwell_positive _)
    exact (r x).2.trans (mul_le_mul_of_nonneg_left (by
      simpa only [PDF.tensor_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (f := fun i => Equilibrium.law (x i))
          (g := fun _ => Equilibrium.cap) (fun _ _ => Equilibrium.law.nonneg _)
          (fun _ _ => Equilibrium.bounded _)) c)
  exact classical_invariant γ T p a (d.of_le (by norm_cast)) b

theorem classical_one (γ T : ℝ) : ClassicalSolvability γ T 1 :=
  classical_small γ T le_rfl

end KacLandau.Appendix
end
