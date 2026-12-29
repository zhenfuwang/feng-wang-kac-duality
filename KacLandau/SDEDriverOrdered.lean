import KacLandau.SDEDriverRepresentation
import KacLandau.SDEParticle

/-!
# The ordered antisymmetric array on the enlarged sample space

Write the channel candidate with the particle labels of §1.2. Reversing
the order of a pair negates every scalar component, pointwise. The two
Kronecker terms in the conditional covariance have opposite signs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

def channel {i j : Fin n} (h : i < j) (a : Axis) : Channel n :=
  (⟨(i,j),(mem_edges _).mpr h⟩,a)

def delta (i j k l : Fin n) (a b : Axis) : ℝ :=
  (if i = k ∧ j = l ∧ a = b then 1 else 0) -
    (if i = l ∧ j = k ∧ a = b then 1 else 0)

theorem delta_left (i j k l : Fin n) (a b : Axis) :
    delta j i k l a b = -delta i j k l a b := by
  simp only [delta,neg_sub]
  congr 1 <;> split_ifs <;> first | rfl | tauto

theorem delta_right (i j k l : Fin n) (a b : Axis) :
    delta i j l k a b = -delta i j k l a b := by simp [delta]

theorem delta_upper {i j k l : Fin n} (hi : i < j) (hk : k < l) (a b : Axis) :
    ⟪unitDir (channel hi a),unitDir (channel hk b)⟫ = delta i j k l a b := by
  have e : ¬ (i = l ∧ j = k ∧ a = b) := by
    rintro ⟨rfl,rfl,_⟩
    exact hi.not_ge hk.le
  simp [unitDir,EuclideanSpace.inner_single_left,channel,
    delta,e,and_assoc]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

/-- Strictly upper triangular values of the completed channel array. -/
def upperValues (t : ℝ≥0) (q : Source n Ω) : Increments n :=
  fun i j a => if h : (i,j) ∈ edges n then L.candidate I (⟨(i,j),h⟩,a) t q else 0

def ordered (i j : Fin n) (a : Axis) (t : ℝ≥0) (q : Source n Ω) :=
  oriented (L.upperValues I t q) i j a

/-- Three-dimensional ordered driver candidate. -/
def pairPath (i j : Fin n) (t : ℝ≥0) (q : Source n Ω) : Velocity :=
  WithLp.toLp 2 (fun a => L.ordered I i j a t q)

theorem ordered_skew (i j : Fin n) (a : Axis) (t : ℝ≥0) (q : Source n Ω) :
    L.ordered I j i a t q = -L.ordered I i j a t q :=
  oriented_skew _ _ _ _

theorem pairPath_skew (i j : Fin n) (t : ℝ≥0) (q : Source n Ω) :
    L.pairPath I j i t q = -L.pairPath I i j t q := by
  ext a
  exact L.ordered_skew I i j a t q

theorem pairPath_diag (i : Fin n) (t : ℝ≥0) (q : Source n Ω) :
    L.pairPath I i i t q = 0 := by
  ext a
  simp [pairPath,ordered,oriented]

theorem ordered_upper {i j : Fin n} (h : i < j) (a : Axis) (t : ℝ≥0) (q : Source n Ω) :
    L.ordered I i j a t q = L.candidate I (channel h a) t q := by
  rw [ordered,oriented,ite_eq_left h,upperValues,dite_eq_left ((mem_edges _).mpr h)]
  rfl

theorem ordered_increment (i j : Fin n) (a : Axis) (s t : ℝ) (q : Source n Ω) :
    oriented (upperIncrement (fun c t q => L.candidate I c t q) s t q) i j a =
    L.ordered I i j a t.toNNReal q - L.ordered I i j a s.toNNReal q := by
  unfold ordered oriented upperIncrement upperValues increment
  split_ifs <;> simp
  ring

theorem pairPath_start : ∀ᵐ q ∂source n μ, ∀ i j, L.pairPath I i j 0 q = 0 := by
  filter_upwards [ae_all_iff.mpr (L.path_zero I)] with q e
  intro i j
  ext a
  simp [pairPath,ordered,oriented,upperValues,e]

theorem ordered_mean (i j : Fin n) (a : Axis) (u : s ≤ t)
    (b : MeasurableSet[Past X m s] B) :
    (∫ q in Prod.fst ⁻¹' B, L.ordered I i j a t q - L.ordered I i j a s q ∂source n μ) = 0 := by
  rcases lt_trichotomy i j with h|h|h
  · simp only [L.ordered_upper I h]
    exact L.conditional_mean I _ u b
  · subst j
    simp [ordered,oriented]
  · simp_rw [L.ordered_skew I j i,L.ordered_upper I h,neg_sub_neg,
      show ∀ q, L.candidate I (channel h a) s q - L.candidate I (channel h a) t q =
        -(L.candidate I (channel h a) t q - L.candidate I (channel h a) s q)
        from fun q => (neg_sub _ _).symm]
    rw [integral_neg,L.conditional_mean I _ u b,neg_zero]

theorem ordered_covariance (i j k l : Fin n) (a r : Axis) (u : s ≤ t)
    (b : MeasurableSet[Past X m s] B) :
    (∫ q in Prod.fst ⁻¹' B, (L.ordered I i j a t q - L.ordered I i j a s q) *
      (L.ordered I k l r t q - L.ordered I k l r s q) ∂source n μ) =
      μ.real B * (((t:ℝ)-s) * delta i j k l a r) := by
  have w {i j : Fin n} (h : i < j) (k l : Fin n) :
      (∫ q in Prod.fst ⁻¹' B, (L.ordered I i j a t q - L.ordered I i j a s q) *
        (L.ordered I k l r t q - L.ordered I k l r s q) ∂source n μ) =
        μ.real B * (((t:ℝ)-s) * delta i j k l a r) := by
    simp only [L.ordered_upper I h]
    rcases lt_trichotomy k l with g|g|g
    · simp only [L.ordered_upper I g,← delta_upper h g]
      exact L.conditional_covariance I _ _ u b
    · subst l
      simp [delta,ordered,oriented]
    · simp_rw [L.ordered_skew I l k,L.ordered_upper I g,neg_sub_neg,
        show ∀ q, L.candidate I (channel g r) s q - L.candidate I (channel g r) t q =
        -(L.candidate I (channel g r) t q - L.candidate I (channel g r) s q)
          from fun q => (neg_sub _ _).symm,mul_neg,integral_neg]
      rw [L.conditional_covariance I _ _ u b,delta_upper h g,delta_right i j l k,
        mul_neg,mul_neg]
  rcases lt_trichotomy i j with h|h|h
  · exact w h k l
  · subst j
    have z := delta_left i i k l a r
    rw [show delta i i k l a r = 0 by linarith]
    simp [ordered,oriented]
  · simp_rw [L.ordered_skew I j i,neg_sub_neg]
    rw [delta_left j i]
    have q := w h k l
    simp_rw [show ∀ q, L.ordered I j i a s q - L.ordered I j i a t q =
        -(L.ordered I j i a t q - L.ordered I j i a s q) from fun q => (neg_sub _ _).symm,
        neg_mul,integral_neg,q,mul_neg]

end WienerIntegral
end KacLandau.SDE.Driver
end
