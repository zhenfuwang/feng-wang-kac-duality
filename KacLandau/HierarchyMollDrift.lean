import KacLandau.HierarchyMollParts

/-! # Cancellation of the drift in the localized backward diffusion

With the drift B equal to the row divergence of A, the equation
∂ₜu + div(A∇u) + B·∇u = g has double-divergence coefficients
F = 0 and G = g + (div B)u. We require these identities only where
the spatial probe or its derivatives are nonzero. Thus commutators
of a separate localization outside the probe are allowed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A : ι → ι → ℝ → Config n → ℝ}
    {F B : ι → ℝ → Config n → ℝ} {e : ι → Config n}
    {W Q g : ℝ × Config n → ℝ} {D : ι → ℝ × Config n → ℝ}

def testFlux (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (B : ι → ℝ → Config n → ℝ) (W : ℝ × Config n → ℝ) (j : ι) (z : ℝ × Config n) :=
  (∑ i, A i j z.1 z.2 * probeDir (e i) W z) - B j z.1 z.2 * W z

def testDiv (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (B : ι → ℝ → Config n → ℝ) (W : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  ∑ j, probeDir (e j) (testFlux e A B W j) z

structure OnProbe (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (F B : ι → ℝ → Config n → ℝ) (G u : ℝ → Config n → ℝ)
    (g W : ℝ × Config n → ℝ) (z : ℝ × Config n) : Prop where
  first : ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 →
    (∑ j, partialAt (e j) (A i j) z) * u z.1 z.2 - F i z.1 z.2 = B i z.1 z.2 * u z.1 z.2
  scalar : W z ≠ 0 → G z.1 z.2 = g z + ∑ i, partialAt (e i) (B i) z * u z.1 z.2

theorem onProbe_of_div (z : ℝ × Config n)
    (drift : ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 →
      (∑ j, partialAt (e j) (A i j) z) = B i z.1 z.2)
    (f : ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 → F i z.1 z.2 = 0)
    (h : W z ≠ 0 → G z.1 z.2 = g z + (∑ i, partialAt (e i) (B i) z) * u z.1 z.2) :
    OnProbe e A F B G u g W z :=
  ⟨fun i d => by rw [drift i d,f i d,sub_zero],fun d => by rw [h d,Finset.sum_mul]⟩

def correction (e : ι → Config n) (B : ι → ℝ → Config n → ℝ)
    (β : Truncation) (W : ℝ × Config n → ℝ) (u : ℝ → Config n → ℝ)
    (D : ι → ℝ × Config n → ℝ) (i : ι) (z : ℝ × Config n) :=
  factorDir (e i) β W (Function.uncurry u) (D i) z * (B i z.1 z.2 * u z.1 z.2) +
    factor β W (Function.uncurry u) z * productDerivative (e i) (B i) u (D i) z

def diffusionForm (A : ι → ι → ℝ → Config n → ℝ) (D : ι → ℝ × Config n → ℝ)
    (z : ℝ × Config n) := ∑ i, D i z * ∑ j, A i j z.1 z.2 * D j z

theorem drift_cancel (β : Truncation) (D : ι → ℝ × Config n → ℝ) {z : ℝ × Config n}
    (h : OnProbe e A F B G u g W z) :
    factor β W (Function.uncurry u) z * g z +
        (∑ i, testFlux e A B W i z * (β.first (u z.1 z.2) * D i z)) +
        W z * β.second (u z.1 z.2) * diffusionForm A D z =
      factor β W (Function.uncurry u) z * G z.1 z.2 +
        ∑ i, (factorDir (e i) β W (Function.uncurry u) (D i) z * limitingFlux e A F u D i z -
          correction e B β W u D i z) := by
  let H (i : ι) := ∑ j, A i j z.1 z.2 * D j z
  let J := β.first (u z.1 z.2)
  let K := β.second (u z.1 z.2)
  let R (i : ι) := partialAt (e i) (B i) z * u z.1 z.2
  have q (i) : factorDir (e i) β W (Function.uncurry u) (D i) z *
      limitingFlux e A F u D i z - correction e B β W u D i z =
      J * probeDir (e i) W z * H i + W z * K * (D i z * H i) -
      J * W z * (B i z.1 z.2 * D i z) - J * W z * R i := by
    by_cases d : W z ≠ 0 ∨ probeDir (e i) W z ≠ 0
    · have j : limitingFlux e A F u D i z = H i + B i z.1 z.2 * u z.1 z.2 := by
        simp only [limitingFlux,productDerivative,Function.uncurry,Finset.sum_add_distrib,
          ← Finset.sum_mul,add_sub_assoc,h.first i d,H]
      rw [j]
      simp only [correction,factorDir,factor,productDerivative,Function.uncurry,J,K,R]
      ring
    push Not at d
    simp [correction,factorDir,factor,d.1,d.2]
  have r : factor β W (Function.uncurry u) z * G z.1 z.2 =
      J * W z * g z + ∑ i, J * W z * R i := by
    by_cases d : W z = 0
    · simp [factor,d]
    rw [h.scalar d,mul_add,Finset.mul_sum]
    rfl
  have y : (∑ i, testFlux e A B W i z * (J * D i z)) =
      (∑ i, J * probeDir (e i) W z * H i) - ∑ i, J * W z * (B i z.1 z.2 * D i z) := by
    simp only [testFlux,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,H,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact Finset.sum_congr rfl fun i _ => by ring
  change J * W z * g z + (∑ i, testFlux e A B W i z * (J * D i z)) +
    W z * K * (∑ i, D i z * H i) = _
  rw [y,r,Finset.mul_sum]
  simp only [q,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

end KacLandau.Hierarchy.Bridge.Moll
end
