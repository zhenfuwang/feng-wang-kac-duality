import KacLandau.HierarchyPhysicalWeak

/-! # Time localization of the distributional equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

namespace Physical


theorem ramps_congr {y z Y Z : ℝ → ℝ} (e : Trace.Ramps T y z 0)
    (p : y =ᵐ[times T] Y) (q : z =ᵐ[times T] Z) : Trace.Ramps T Y Z 0 := by
  intro r hr
  have l : Ioc r T ⊆ Icc 0 T := (Ioc_subset_Ioc hr.1.le le_rfl).trans Ioc_subset_Icc_self
  have k := e r hr
  rw [intervalIntegral.integral_of_le hr.2.le,intervalIntegral.integral_of_le hr.2.le] at k ⊢
  rw [← integral_congr_ae (ae_restrict_of_ae_restrict_of_subset l p),k]
  congr 1
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset l q).mono
    fun t ht => congrArg ((t-r)*·) ht)

def localRhs (γ s T : ℝ) (f : Curve) (u g w : ℝ → Config n → ℝ) (t : ℝ) (x : Config n) :=
  g t x + (∑ l, cBar γ (f (max (s/2) (min t T))).val (x l)) * u t x + w t x

theorem local_action (γ : ℝ) (f : Curve) (hs : 0 < s)
    {u g U G W : ℝ → Config n → ℝ}
    (p : ∀ᵐ t ∂times T, ∀ x, U t x = rise s t * u t x)
    (q : ∀ᵐ t ∂times T, ∀ x, G t x = rise s t * g t x)
    (w : ∀ᵐ t ∂times T, ∀ x, W t x = speed s t * u t x)
    (ψ : Config n → ℝ) :
    (fun t => action basisAt (fun i j => block γ f i j t) 0
      (fun x => rise s t * g t x + (∑ l, cBar γ (f t).val (x l)) * (rise s t * u t x) +
        speed s t * u t x) (fun x => rise s t * u t x) ψ) =ᵐ[times T]
    (fun t => action basisAt (fun i j => block γ f i j (max (s/2) (min t T))) 0
      (localRhs γ s T f U G W t) (U t) ψ) := by
  filter_upwards [p,q,w,ae_restrict_mem measurableSet_Icc] with t a b c ht
  rcases le_total t (s/2) with l|l
  · simp only [action,localRhs,a,b,c,(rise_off hs t l).1,zero_mul,mul_zero]
  simp only [action,localRhs,a,b,c,min_eq_left ht.2,max_eq_right l]

end Physical

end KacLandau.Hierarchy.Exchange
end
