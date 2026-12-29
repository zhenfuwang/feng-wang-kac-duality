import KacLandau.HierarchyWeak
import KacLandau.AngularIntegral

/-!
# Splitting the generator into its three pair blocks

Averaging over all hidden labels makes the formula valid even before
permutation symmetry is imposed. In particular the mixed block is the
average of both orders. The diagonal is zero and there are no hidden
terms when all labels have been retained.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.Hierarchy
open Cluster
variable {N : ℕ}

def blockSum (A : Fin N → Fin N → ℝ) (s t : Labels N) :=
  ∑ i ∈ s, ∑ j ∈ t, A i j

def innerBlock (L : Labels N → Fin N → Fin N → ℝ) (s : Labels N) :=
  blockSum (L s) s s

def mixedBlock (L : Labels N → Fin N → Fin N → ℝ) (s : Labels N) :=
  (blockSum (L s) s sᶜ + blockSum (L s) sᶜ s) / (2 * (sᶜ.card : ℝ))

def timeBlock (D : Table N) (s : Labels N) := D s / (sᶜ.card : ℝ)

def externalBlock (L : Labels N → Fin N → Fin N → ℝ) (D : Table N) (s : Labels N) :=
  (((sᶜ.card : ℝ) - 1) * D s - blockSum (L s) sᶜ sᶜ / 2) /
    ((sᶜ.card : ℝ) * (sᶜ.card - 1 : ℝ))

theorem regroup (hN : 0 < N) (L : Labels N → Fin N → Fin N → ℝ) (D : Table N)
    (s : Labels N) (diag : ∀ i, L s i i = 0) (empty : sᶜ = ∅ → D s = 0) :
    D s - (∑ i, ∑ j, L s i j) / (2 * (N : ℝ)) =
      marginalRhs (innerBlock L) (mixedBlock L) (externalBlock L D) (timeBlock D) s := by
  have h : (sᶜ.card : ℝ) = N - (s.card : ℝ) := by
    rw [card_compl,Nat.cast_sub (card_le_univ s),Fintype.card_fin]
  have m : (s.card : ℝ) = N - (sᶜ.card : ℝ) := by linarith
  have e : (∑ i, ∑ j, L s i j) = blockSum (L s) s s + blockSum (L s) s sᶜ +
      (blockSum (L s) sᶜ s + blockSum (L s) sᶜ sᶜ) := by
    unfold blockSum
    rw [← sum_add_sum_compl s (fun i => ∑ j, L s i j), ← sum_add_distrib, ← sum_add_distrib]
    simp only [sum_add_sum_compl]
  rw [e]
  unfold marginalRhs innerBlock mixedBlock externalBlock timeBlock
  rw [m]
  have p : (N : ℝ) ≠ 0 := by positivity
  by_cases z : sᶜ = ∅
  · simp [empty z,z,blockSum,neg_div]
  have c : (sᶜ.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr z)
  by_cases o : sᶜ.card = 1
  · obtain ⟨i,t⟩ := card_eq_one.mp o
    have k : blockSum (L s) sᶜ sᶜ = 0 := by simp [blockSum,t,diag]
    simp only [o,k,Nat.cast_one,sub_self,zero_mul,mul_zero,div_zero,div_one]
    field_simp
    ring
  have j : (sᶜ.card : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast o)
  field_simp
  ring

def L (γ : ℝ) (g : Factors N) (P : PDF Velocity) (W : Test (Config N))
    (s : Labels N) (i j : Fin N) :=
  pair (edgeAction γ (product (mix g s P)).val i j) W

def D (g : Factors N) (P : PDF Velocity) (a : Velocity → ℝ) (W : Test (Config N))
    (s : Labels N) := pair (mixedDot g s P a) W

theorem pair_sum {ι : Type} (s : Finset ι) (W : Test (Config N)) (g : ι → Config N → ℝ)
    (i : ∀ j, Integrable (g j)) :
    pair (fun x => ∑ j ∈ s, g j x) W = ∑ j ∈ s, pair (g j) W := by
  unfold pair
  simp only [sum_mul]
  rw [integral_finsetSum _ fun j _ => W.mul (i j)]

variable {γ t T : ℝ} {g : Factors N} {f : Curve} {a : ScalarField}
    {W : ℝ → Test (Config N)} {w : Test (Config N)}
    (hN : 0 < N) (p : ∀ i, Profile (g i).val) (h : Regular f a)
    (lo : -3 ≤ γ) (hi : γ ≤ 1)
include hN p h lo hi

theorem grouped_flux (ht : 0 < t) (U : Test (Config N)) :
    let A := L γ g (f t) U
    let B := D g (f t) (a t) U
    flux γ g (f t) (a t) U =
      marginalRhs (innerBlock A) (mixedBlock A) (externalBlock A B) (timeBlock B) := by
  intro A B
  funext s
  have m (i) : Profile (mix g s (f t) i).val := by
    unfold mix
    split
    · exact p i
    exact h.profile ht
  have d := product_smooth _ m
  have y := product_domain _ m lo hi
  have z := y.valid
  rw [master_eq γ d] at z
  rw [← regroup hN A B s (fun i => by simp [A,L,pair,edgeAction,pairOp,contract,dot])
    (fun e => by
      have es : s = univ := compl_eq_bot.mp e
      simp [B,D,pair,mixedDot,es])]
  rw [flux,pair_sub (mixed_time g s h ht).1 z.int']
  refine congrArg (B s - ·) ?_
  let R := edgeAction γ (product (mix g s (f t))).val
  have b := y.edge_integrable d
  change (∫ x, ((∑ i, ∑ j, R i j x) / (2 * (N:ℝ))) * U x) = _
  simp only [div_mul_eq_mul_div, integral_div]
  congr 1
  exact (pair_sum univ U (fun i x => ∑ j, R i j x)
    (fun i => integrable_finsetSum _ fun j _ => b i j)).trans
      (sum_congr rfl fun i _ => pair_sum univ U (R i) (b i))

theorem finite_hierarchy (r : Represents γ T w W) (ht : t ∈ Set.Ioo 0 T) (s : Labels N) :
    let A := L γ g (f t) (W t)
    let B := D g (f t) (a t) (W t)
    HasDerivAt (fun u => ∫ x, marginal (f u).prob (W u).val s x ∂(product g).prob)
      (marginalRhs (innerBlock A) (mixedBlock A) (externalBlock A B) (timeBlock B) s) t ∧
    HasDerivAt (fun u => ∫ x, cumulant (f u).prob (W u).val s x ∂(product g).prob)
      (correlationRhs (contrast (innerBlock A)) (contrast (mixedBlock A))
        (contrast (externalBlock A B)) (contrast (timeBlock B)) s) t := by
  intro A B
  rw [← contrast_rhs, ← grouped_flux hN p h lo hi ht.1 (W t)]
  exact ⟨marginal_weak g s p h lo hi r ht, cumulant_weak g s p h lo hi r ht⟩

end KacLandau.Hierarchy
end
