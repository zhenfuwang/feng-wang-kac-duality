import KacLandau.HierarchyPhysicalExtAux

/-! # Ellipticity of the extended block matrix

Interpolate between the Landau matrix and its constant lower bound
times the identity. The coercivity constant is unchanged by taking
the direct sum over particles.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Exchange.PhysicalExt
open Bridge Bridge.Moll

variable {γ M s T κ : ℝ} {f : Curve} {a : ScalarField} {n : ℕ}

def diagonal (κ : ℝ) : Mat := fun i j => if i = j then κ else 0

theorem diagonal_form (κ : ℝ) (d : Vec) : form (diagonal κ) d d = κ * vecSq d := by
  simp [form,contract,outer,diagonal,ite_mul,vecSq,Finset.mul_sum,sq]

theorem interpolate_form (A : Mat) (κ r : ℝ) (d : Vec) :
    form (fun i j => diagonal κ i j + r * (A i j - diagonal κ i j)) d d =
      κ * vecSq d + r * (form A d d - κ * vecSq d) := by
  rw [← diagonal_form]
  simp only [form,contract,outer,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def blendedMatrix (γ : ℝ) (f : Curve) (s T κ : ℝ) (θ : ContDiffBump (0 : Velocity))
    (t : ℝ) (x : Velocity) : Mat :=
  fun i j => blend θ (diagonal κ i j)
    (fun r y => aBar γ (f (max s (min r T))).val y i j) t x

def extended (γ : ℝ) (f : Curve) (s T κ : ℝ) (θ : ContDiffBump (0 : Velocity))
    (i j : Index n) (t : ℝ) (x : Config n) :=
  if i.1 = j.1 then blendedMatrix γ f s T κ θ t (x i.1) i.2 j.2 else 0

def extendedDrift (γ : ℝ) (f : Curve) (s T : ℝ) (θ : ContDiffBump (0 : Velocity))
    (i : Index n) (t : ℝ) (x : Config n) :=
  blend θ 0 (fun r y => bBar γ (f (max s (min r T))).val y i.2) t (x i.1)

theorem matrix_form (θ : ContDiffBump (0 : Velocity))
    (e : ∀ t ∈ Ioc 0 T, ∀ x ∈ closedBall 0 θ.rOut, ∀ v : Velocity,
      κ * kinetic v ≤ form (aBar γ (f t).val x) v.ofLp v.ofLp)
    (hs : 0 < s) (st : s < T) (t : ℝ) (x : Velocity) (d : Vec) :
    κ * vecSq d ≤ form (blendedMatrix γ f s T κ θ t x) d d := by
  let p := max s (min t T)
  let A := aBar γ (f p).val x
  have hp : p ∈ Ioc 0 T := ⟨hs.trans_le (le_max_left _ _),max_le st.le (min_le_right _ _)⟩
  change _ ≤ form (fun i j => diagonal κ i j + θ x * (A i j - diagonal κ i j)) d d
  rw [interpolate_form]
  apply le_add_of_nonneg_right
  by_cases hx : x ∈ closedBall 0 θ.rOut
  · apply mul_nonneg θ.nonneg
    exact sub_nonneg.mpr (by
      simpa only [kinetic_vec,WithLp.ofLp_toLp] using e p hp x hx (WithLp.toLp 2 d))
  have z : θ x = 0 := image_eq_zero_of_notMem_tsupport (by rwa [θ.tsupport_eq])
  simp [z]

theorem blocks (A : Fin n → Mat) (d : Index n → ℝ) :
    (∑ i, d i * ∑ j, (if i.1 = j.1 then A i.1 i.2 j.2 else 0) * d j) =
      ∑ l, form (A l) (fun i => d (l,i)) (fun i => d (l,i)) := by
  simp only [Fintype.sum_prod_type,ite_mul,zero_mul]
  unfold form contract outer
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem extended_elliptic (θ : ContDiffBump (0 : Velocity))
    (e : ∀ t ∈ Ioc 0 T, ∀ x ∈ closedBall 0 θ.rOut, ∀ v : Velocity,
      κ * kinetic v ≤ form (aBar γ (f t).val x) v.ofLp v.ofLp)
    (hs : 0 < s) (st : s < T) (t : ℝ) :
    Elliptic κ (fun i j : Index n => extended γ f s T κ θ i j t) := by
  intro x d
  unfold extended
  rw [blocks (fun i => blendedMatrix γ f s T κ θ t (x i)) d,
    Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => matrix_form θ e hs st t (x i) (fun j => d (i,j))

end KacLandau.Hierarchy.Exchange.PhysicalExt
end
