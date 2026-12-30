import KacLandau.HierarchyIdentifyKeep

/-! # The physical adjoint as a sum of diagonal marginal forms -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {ψ q : Config n → ℝ}

theorem compact_sum {ι : Type} {r : Finset ι} {F : ι → Config n → ℝ}
    (h : ∀ i ∈ r, HasCompactSupport (F i)) :
    HasCompactSupport (fun x => ∑ i ∈ r, F i x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i r e ih =>
    simp only [sum_insert e]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j l => h j (Finset.mem_insert_of_mem l))

theorem point_reg (s : Spatial γ P.val) (m : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ)
    (i : Fin n) : Continuous (point γ P ψ i) ∧ HasCompactSupport (point γ P ψ i) := by
  have a (j l) : Continuous (fun x : Config n => aBar γ P.val (x i) j l) :=
    (s.da j l).continuous.comp (continuous_apply _)
  have b : Continuous (fun x : Config n => cBar γ P.val (x i)) :=
    s.dc.continuous.comp (continuous_apply _)
  unfold point contract
  exact ⟨(continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
    (a j l).mul (dd_test m k _ _).1).sub (b.mul m.continuous),
    (compact_sum fun j _ => compact_sum fun l _ =>
      (dd_test m k _ _).2.mul_left).sub k.mul_left⟩

def localRate (γ : ℝ) (P : PDF Velocity) (ψ q : Config n → ℝ) :=
  ∑ i, ∫ x, q x * point γ P ψ i x

theorem raw_int (h : Positive f a) (ht : 0 < t)
    (i : MemLp (fun x => √((f t).tensor n x) * q x) 2 volume)
    {r : Config n → ℝ} (c : Continuous r) (k : HasCompactSupport r) :
    Integrable (fun x => q x * r x / (f t).tensor n x) (law n (f t).prob) ∧
    (∫ x, q x * r x / (f t).tensor n x ∂law n (f t).prob) = ∫ x, q x * r x := by
  rw [← PDF.prob_tensor,PDF.expect,PDF.expect_int]
  simp only [mul_div_cancel₀ _ (h.tensor ht _).ne']
  exact ⟨Physical.compact_mul h ht i c k,trivial⟩

theorem action_local (h : Positive f a) (ht : 0 < t) (s : Spatial γ (f t).val)
    (i : MemLp (fun x => √((f t).tensor n x) * q x) 2 volume)
    (m : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ) (η ξ : ℝ) :
    action basisAt (fun i j => block γ f i j t) 0
      (fun x => (∑ l, cBar γ (f t).val (x l)) * (η * q x) + ξ * q x)
      (fun x => η * q x) ψ =
      -(η * localRate γ (f t) ψ q) + ξ * ∫ x, q x * ψ x := by
  let B (l : Fin n) (x : Config n) := cBar γ (f t).val (x l)
  let A (l : Fin n) (j b : Axis) (x : Config n) :=
    aBar γ (f t).val (x l) j b * dd (axis l j) (axis l b) ψ x
  have c (l) : Integrable (fun x => q x * (B l x * ψ x)) :=
    Physical.compact_mul h ht i
      ((s.dc.continuous.comp (continuous_apply l)).mul m.continuous) k.mul_left
  have u (l j b) : Integrable (fun x => q x * A l j b x) :=
    Physical.compact_mul h ht i
      (((s.da j b).continuous.comp (continuous_apply l)).mul (dd_test m k _ _).1)
      (dd_test m k _ _).2.mul_left
  have v (l j) := integrable_finsetSum Finset.univ fun b _ => u l j b
  have w (l) := integrable_finsetSum Finset.univ fun j _ => v l j
  have y := integrable_finsetSum Finset.univ fun l _ => c l
  have e (l : Fin n) : (∫ x, q x * point γ (f t) ψ l x) =
      (∑ j, ∑ b, ∫ x, q x * A l j b x) - ∫ x, q x * (B l x * ψ x) := by
    simp only [point,contract,mul_sub,mul_sum]
    erw [integral_sub (w l) (c l),integral_finsetSum _ fun j _ => v l j]
    simp only [integral_finsetSum _ fun b _ => u l _ b]
  have d (x : Config n) :
      ((∑ l, cBar γ (f t).val (x l)) * (η * q x) + ξ * q x) * ψ x =
      η * (∑ l, q x * (B l x * ψ x)) + ξ * (q x * ψ x) := by
    simp only [B,← mul_sum,← sum_mul]
    ring
  have j := Physical.compact_mul h ht i m.continuous k
  have row (l : Fin n) (j : Axis) :
      (∑ z : Index n, ∫ x, block γ f (l,j) z t x * (η * q x) * dd (basisAt (l,j)) (basisAt z) ψ x) =
      ∑ b, η * ∫ x, q x * A l j b x := by
    rw [Fintype.sum_prod_type,sum_eq_single l]
    · refine sum_congr rfl fun b _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [block,↓reduceIte,basisAt,A]
      ring
    · intro l' _ ne
      simp [block,Ne.symm ne]
    simp
  unfold action localRate
  simp only [d,e,Pi.zero_apply,zero_mul,integral_zero,add_zero]
  rw [Fintype.sum_prod_type]
  simp only [row]
  rw [integral_add (y.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ fun l _ => c l]
  simp only [sum_sub_distrib,← mul_sum]
  ring

end KacLandau.Hierarchy.Exchange.Identify
end
