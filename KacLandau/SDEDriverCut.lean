import KacLandau.SDEDriverResidual

/-! # Restrictions in the Hilbert spaces of integrands and gains -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set Ω}

def cut (h : MeasurableSet s) : Lp E 2 μ →L[ℝ] Lp E 2 μ := by
  let f (x : Lp E 2 μ) := ((Lp.memLp x).indicator h).toLp _
  have e (x : Lp E 2 μ) : (f x : Ω → E) =ᵐ[μ] s.indicator (x : Ω → E) :=
    ((Lp.memLp x).indicator h).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ := {
    toFun := f
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [e (x+y),e x,e y,Lp.coeFn_add x y,Lp.coeFn_add (f x) (f y)]
        with q a b c d g
      rw [a,g,Pi.add_apply,b,c]
      by_cases k : q ∈ s
      · rw [indicator_of_mem k,indicator_of_mem k,indicator_of_mem k,d,Pi.add_apply]
      · simp [k]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [e (c • x),e x,Lp.coeFn_smul c x,Lp.coeFn_smul c (f x)]
        with q a b d g
      by_cases k : q ∈ s <;> simp [a,b,d,g,k] }
  refine L.mkContinuous 1 fun x => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [e x] with q a
  change ‖f x q‖ ≤ _
  by_cases k : q ∈ s <;> simp [a,k]

theorem cut_ae (h : MeasurableSet s) (x : Lp E 2 μ) :
    (cut h x : Ω → E) =ᵐ[μ] s.indicator (x : Ω → E) :=
  ((Lp.memLp x).indicator h).coeFn_toLp

theorem cut_adjoint (h : MeasurableSet s) (x y : Lp E 2 μ) :
    ⟪cut h x,y⟫ = ⟪x,cut h y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae h x,cut_ae h y] with q a b
  by_cases k : q ∈ s <;> simp [a,b,k]

section
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {H : ι → E} {K : ι → F}
    {J : E →L[ℝ] F} {R : E →L[ℝ] E}
    (e : ∀ i, J (H i) = K i ∧ R (H i) = 0)
    (c : ∀ x y, ⟪J x,J y⟫ + ⟪R x,R y⟫ = ⟪x,y⟫)
    (p : ∀ x, R (R x) = R x)
    (v : ∀ x, J (R x) = 0)
    (g : ∀ x, (x-R x,J x) ∈ (Submodule.span ℝ (range (fun i => (H i,K i)))).topologicalClosure)

theorem closed_linear (U V : E →L[ℝ] G) (z : ∀ i, U (H i) = V (H i))
    {x : E} {y : F} (h : (x,y) ∈ (Submodule.span ℝ
      (range (fun i => (H i,K i)))).topologicalClosure) :
    U x = V x := by
  let S := Submodule.span ℝ (range (fun i => (H i,K i)))
  have a : EqOn (fun w : E × F => U w.1) (fun w => V w.1) (S : Set (E × F)) := by
    intro w hw
    change w ∈ Submodule.span ℝ _ at hw
    change U w.1 = V w.1
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i,rfl⟩ := hw; exact z i
    | zero => simp
    | add _ _ _ _ u v => simp only [Prod.fst_add,map_add,u,v]
    | smul _ _ _ u => simp only [Prod.smul_fst,map_smul,u]
  exact a.closure (by fun_prop) (by fun_prop) h

include c p v g in
theorem commute (T : E →L[ℝ] E) (t : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫)
    (z : ∀ i, R (T (H i)) = 0) (x : E) :
    R (T x) = T (R x) := by
  have b : R (T (x-R x)) = 0 :=
    closed_linear (R.comp T) 0 z (g x)
  rw [map_sub,map_sub,sub_eq_zero] at b
  rw [b]
  let y := T (R x)
  have a (i) : ⟪y,H i⟫ = 0 := by
    unfold y
    rw [t,← c,v,z,inner_zero_left,inner_zero_right,add_zero]
  have w := closed_orthogonal (g y) (u := y) (v := 0) fun i => by
    rw [a,inner_zero_left,add_zero]
  rw [inner_zero_left,add_zero] at w
  have r : ⟪R y,y-R y⟫ = 0 := by
    rw [← c,v,inner_zero_left,map_sub,p,sub_self,inner_zero_right,add_zero]
  have d : ⟪y-R y,y-R y⟫ = 0 := by rw [inner_sub_left,w,r,sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp d)).symm

end
end KacLandau.SDE.Driver
end
