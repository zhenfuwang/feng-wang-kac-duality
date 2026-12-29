import KacLandau.TensorOperator
import KacLandau.TensorTime

/-! # The exact two-body defect, including the missing diagonal -/

noncomputable section
open MeasureTheory Finset

namespace KacLandau

variable {n : ℕ}

section Abstract
variable {X : Type*}

def centeredKernel (Q : X × X → ℝ) (u : X → ℝ) (z : X × X) :=
  (u z.1 + u z.2 - Q z) / 2

theorem defect_eq (Q : X × X → ℝ) (u : X → ℝ) (x : Fin n → X) :
    defect (centeredKernel Q u) u x = ∑ i, u (x i) -
      (∑ i, ∑ j, off Q i j x) / (2 * (n:ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp [defect,pairSum,empirical]
  have e (i j : Fin n) : off (centeredKernel Q u) i j x =
      (u (x i) + u (x j) - off Q i j x) / 2 - if i = j then u (x i) else 0 := by
    by_cases h : i = j
    · subst j
      simp [off]
    · simp [off,h,centeredKernel]
  simp only [defect,pairSum,empirical,e,sum_sub_distrib,← sum_div,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_ite_eq,mem_univ,↓reduceIte]
  field_simp
  ring

variable [MeasureSpace X] [SigmaFinite (volume : Measure X)]

theorem pair_ae {i j : Fin n} (h : i ≠ j) {p : X × X → Prop}
    (hp : ∀ᵐ z, p z) : ∀ᵐ x : Fin n → X, p (x i,x j) := by
  classical
  let e := two i j
  let s : Fin n → Prop := fun k => k ∈ Set.range e
  let : Fintype (Subtype s) := Subtype.fintype s
  let f : Fin 2 ≃ Subtype s := Equiv.ofInjective e (two_inj h)
  have a := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => (volume : Measure X)) s
  have b := (measurePreserving_piCongrLeft (fun _ : Subtype s => (volume : Measure X)) f).symm
  have c := (measurePreserving_finTwoArrow (volume : Measure X)).comp b
  exact a.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
    (c.quasiMeasurePreserving.ae hp))

end Abstract

variable (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ)

def score (P : PDF Velocity) (a : Velocity → ℝ) (v : Velocity) := a v / P v

def ratio (γ : ℝ) (P : PDF Velocity) (z : Velocity × Velocity) :=
  raw γ P.val z.1 z.2 / (P z.1 * P z.2)

def collisionKernel (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ) :=
  centeredKernel (ratio γ P) (score P a)

def SupportedPair (γ : ℝ) (P : PDF Velocity) :=
  ∀ᵐ z : Velocity × Velocity, (P z.1 * P z.2) * ratio γ P z = raw γ P.val z.1 z.2

theorem tensor_defect (d : Profile P.val)
    (b : ∀ᵐ v, P v * score P a v = a v) (c : SupportedPair γ P) (n : ℕ) :
    ∀ᵐ x : Config n, tensorDot n P.val a x - landauMaster γ n (P.tensor n).val x =
      P.tensor n x * defect (collisionKernel γ P a) (score P a) x := by
  have s : ∀ᵐ x : Config n, ∀ i, P (x i) * score P a (x i) = a (x i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (α := fun _ : Fin n => Velocity) (fun _ => volume) i).ae b
  have r : ∀ᵐ x : Config n, ∀ i j, i ≠ j →
      (P (x i) * P (x j)) * ratio γ P (x i,x j) = raw γ P.val (x i) (x j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact ae_of_all _ fun _ he => (he h).elim
    exact (pair_ae h c).mono fun _ hz _ => hz
  filter_upwards [s,r] with x hx hy
  rw [master_tensor P x γ d,collisionKernel,defect_eq,mul_sub,← mul_div_assoc]
  congr 1
  · unfold tensorDot
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [PDF.tensor_apply,← prod_erase_mul _ _ (mem_univ i),mul_assoc,hx]
  · rw [mul_sum]
    refine congrArg (· / (2 * (n:ℝ))) (sum_congr rfl fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [off,h]
    rw [off,ite_eq_right h,ite_eq_right h,tensor_split _ _ h,mul_assoc,hy _ _ h]

end KacLandau
end
