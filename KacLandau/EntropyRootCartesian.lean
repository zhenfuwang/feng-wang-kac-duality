import KacLandau.EntropyRootProjection

/-!
# Appendix A. Cartesian entropy dissipation for a nonsmooth limiting law

The Landau matrix annihilates the longitudinal component of the
relative gradient. The projected gradient below is determined by its
angular distributional identities on all of configuration space. The
quadratic form has coefficient 4/(2n) in the ordered-pair convention.
-/

noncomputable section
open MeasureTheory Filter Set Real Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {D : Label n → Config n → ℝ}

private theorem contraction (z : Velocity) (p : Vec) :
    ∑ a, ∑ b, (dot (spin a b z).ofLp p)^2 = 2 * form (transverse z) p p := by
  rw [form,← sum_spin_form z (outer p p)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [dot,sq,form,KacLandau.contract,outer,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def cartesian (γ : ℝ) (P : Fin n → Fin n → Config n → Vec) (x : Config n) :=
  4 * ((∑ i, ∑ j, form (diffusion γ (x i - x j)) (P i j x) (P i j x)) / (2 * n))

theorem cartesian_ae (w : AngularRoot γ g D) :
    (fun x => 4 * ∑ l, fullRate γ l x * (D l x)^2) =ᵐ[volume] cartesian γ (projected D) := by
  have d (z : Velocity) (p : Vec) : form (diffusion γ z) p p =
      ‖z‖ ^ γ * form (transverse z) p p := by
    simp only [form,KacLandau.contract,diffusion,mul_sum,mul_assoc]
  filter_upwards [representation w] with x h
  simp only [cartesian,Fintype.sum_prod_type,sum_div]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [fullRate,rel,h,div_pow,← mul_sum,← sum_div,contraction,d]
  ring

theorem cartesian_eq (w : AngularRoot γ g D) :
    Integrable (cartesian γ (projected D)) ∧
      (∫ x, cartesian γ (projected D) x) = production γ D := by
  have a := integrable_finsetSum univ (fun l _ => w.finite l)
  refine ⟨(a.const_mul 4).congr (cartesian_ae w),?_⟩
  rw [← integral_congr_ae (cartesian_ae w),integral_const_mul,integral_finsetSum _ (fun l _ => w.finite l)]
  rfl

/-- Orthogonality fixes the longitudinal ambiguity in the distributional
definition. The angular components are tested against arbitrary compact
C¹ functions, without restrictions at collision diagonals. -/
structure ProjectedRoot (γ : ℝ) (g : PDF (Config n))
    (P : Fin n → Fin n → Config n → Vec) : Prop where
  measurable : ∀ i j a, AEMeasurable (fun x => P i j x a) volume
  diagonal : ∀ i j x, x i = x j → P i j x = 0
  orthogonal : ∀ᵐ x, ∀ i j, dot (x i - x j).ofLp (P i j x) = 0
  components : ∃ D, AngularRoot γ g D ∧
    ∀ᵐ x, ∀ i j a b, D (i,j,a,b) x = dot (spin a b (x i-x j)).ofLp (P i j x) / 2
  finite : Integrable (cartesian γ P)

theorem projected_root (w : AngularRoot γ g D) : ProjectedRoot γ g (projected D) :=
  by
    refine ⟨?_,?_,orthogonal w,⟨D,w,representation w⟩,(cartesian_eq w).1⟩
    · intro i j a
      have e (c : Axis) : Measurable (fun x : Config n => (x i - x j) c) := by fun_prop
      have t : Measurable (fun x : Config n => ‖x i - x j‖^2) := by fun_prop
      exact ((Finset.aemeasurable_fun_sum _ (fun c _ => (e c).aemeasurable.mul
        (w.local_int (i,j,c,a)).aestronglyMeasurable.aemeasurable)).const_mul 2).div
          t.aemeasurable
    intro i j x h
    funext a
    simp [projected,recover,h]

/-- An explicit distributional characterization, with no auxiliary
angular derivative in the statement. The factor one half occurs in
the velocity of the relative rotation. -/
theorem ProjectedRoot.test {P : Fin n → Fin n → Config n → Vec}
    (w : ProjectedRoot γ g P) (i j : Fin n) (a b : Axis)
    {φ : Config n → ℝ} (d : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ x, ((x i - x j) a * P i j x b - (x i - x j) b * P i j x a) / 2 * φ x) =
      -∫ x, √(g x) * tangent (i,j,a,b) φ x := by
  obtain ⟨D,h,e⟩ := w.components
  refine Eq.trans (integral_congr_ae ?_) (h.weak (i,j,a,b) _ d k)
  filter_upwards [e] with x hx
  simp only [hx i j a b,spin_dot]

end KacLandau.Barrier.Entropy.Root

namespace KacLandau.Appendix
open Barrier Barrier.Entropy

/-- The weak entropy inequality in the Cartesian formulation, using
only the transverse part of the relative weak square-root gradient. -/
theorem projected_root_solution {γ T M : ℝ} {n : ℕ} {P : PDF Velocity}
    (sol : ClassicalSolvability γ (T+1) n)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 ≤ T) (ip : Integrable kinetic P.prob)
    (m : 0 ≤ M) (b : ∀ᵐ x, P x ≤ M) :
    ∃ (G : ℝ → PDF (Config n)) (Q : ℝ → Fin n → Fin n → Config n → Vec),
      IntegratedWeak (landauMaster γ n) T (P.tensor n) G ∧ G 0 = P.tensor n ∧
      PairContinuous T G ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), Root.ProjectedRoot γ (G s) (Q s)) ∧
      IntegrableOn (fun s => ∫ x, Root.cartesian γ (Q s) x) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        (∫ s in Ioc 0 t, ∫ x, Root.cartesian γ (Q s) x) = dissipation γ G t ∧
        (G t).entropy + (∫ s in Ioc 0 t, ∫ x, Root.cartesian γ (Q s) x) ≤ n * P.entropy := by
  obtain ⟨G,D,a,z,c,w,j,e⟩ := weak_root_solution sol lo hi p ip m b
  let Q (s) := Root.projected (D s)
  have r : (fun s => ∫ x, Root.cartesian γ (Q s) x) =ᵐ[volume.restrict (Ioc 0 T)]
      fun s => Root.production γ (D s) := w.mono fun _ hs => (Root.cartesian_eq hs).2
  refine ⟨G,Q,a,z,c,w.mono (fun _ hs => Root.projected_root hs),j.congr r.symm,fun t ht => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) r)]
  exact e t ht

end KacLandau.Appendix
end
