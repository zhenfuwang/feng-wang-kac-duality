import KacLandau.HierarchyChargeTensorIntegral

/-! # Tensor-weight transport identity for the hierarchy energy patch -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
open Barrier Bridge.Moll
variable {γ M t T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField} {n : ℕ}

variable {A : Index n → Index n → ℝ → Config n → ℝ}
    {B : Index n → ℝ → Config n → ℝ} {W Q : ℝ × Config n → ℝ}

/-- The transport field of a localized patch. Only coefficients and
their divergences on the support of the cutoff enter this identity. -/
theorem tensor_transport_int (h : SmoothSolution γ M f a) (ht : 0 < t)
    (hp : ∀ y, 0 < f t y) (k : ℕ) (s b : ℝ) (r : Second basisAt T W)
    (ca : ∀ i j, Coefficient (basisAt j) (A i j)) (cb : ∀ i, Coefficient (basisAt i) (B i))
    (matrix : ∀ x ∈ tsupport (cutoff k : Config n → ℝ), ∀ i j : Index n, A i j t x =
      if i.1 = j.1 then aBar γ (f t).val (x i.1) i.2 j.2 else 0)
    (drift : ∀ x ∈ tsupport (cutoff k : Config n → ℝ),
      divB basisAt B (t,x) = ∑ i, cBar γ (f t).val (x i))
    (row : ∀ x ∈ tsupport (cutoff k : Config n → ℝ), ∀ i,
      (∑ j, partialAt (basisAt j) (A i j) (t,x)) = B i t x)
    (weight : ∀ x, W (t,x) = ramp s b t * cutoff k x * (f t).tensor n x)
    (time : ∀ x, Q (t,x) = window s b t * cutoff k x * (f t).tensor n x +
      ramp s b t * cutoff k x * tensorDot n (f t).val (a t) x)
    (φ : Config n → ℝ) (m : Measurable φ) (i : MemLp φ 2 (law n (f t).prob)) :
    (∫ x, (testDiv basisAt A B W (t,x) - Q (t,x)) * φ x) =
      ramp s b t * shellLinear γ k (f t) φ -
      window s b t * ∫ x, cutoff k x * φ x ∂law n (f t).prob := by
  let G (x : Config n) := (∑ j, ∑ c, ∑ l, Transport.error γ k (f t) j c l x) * φ x
  let H (x : Config n) := cutoff k x * φ x
  let J (x : Config n) := ramp s b t * G x - window s b t * H x
  have e : (∫ x, (testDiv basisAt A B W (t,x) - Q (t,x)) * φ x) =
      ∫ x, J x ∂law n (f t).prob := by
    rw [← PDF.prob_tensor,PDF.expect]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Transport.point h ht hp k s b r ca cb matrix drift row weight time x]
    unfold J G H
    ring
  have c := Transport.error_integral (h.spatial ht) hp k i
  have u : Integrable H (law n (f t).prob) :=
    (((cutoff_smooth k).continuous.memLp_of_hasCompactSupport (p := 2) (cutoff_compact k)).integrable_mul
      (show MemLp φ 2 (law n (f t).prob) from ⟨m.aestronglyMeasurable,i.2⟩))
  rw [e,← c.2]
  unfold J
  erw [integral_sub (c.1.const_mul _) (u.const_mul _)]
  rw [integral_const_mul,integral_const_mul]

end KacLandau.Hierarchy.Exchange
end
