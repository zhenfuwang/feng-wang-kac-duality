import KacLandau.ProductBounds
import KacLandau.PairOperator

/-! # Isolating the two colliding factors of the product density -/

noncomputable section
open MeasureTheory Finset

namespace KacLandau

variable {n : ℕ} (P : PDF Velocity) (x : Config n) {i j : Fin n}

def rest (P : PDF Velocity) (x : Config n) (i j : Fin n) :=
  ∏ k ∈ (univ.erase i).erase j, P (x k)

theorem tensor_split (h : i ≠ j) :
    P.tensor n x = rest P x i j * (P (x i) * P (x j)) := by
  rw [PDF.tensor_apply,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  unfold rest
  ring

theorem shifted_split (h : i ≠ j) :
    (fun z => P.tensor n (x + kick i j z)) =
      fun z => rest P x i j * dualShift P.val (x i) (x j) z := by
  funext z
  have e : rest P (x + kick i j z) i j = rest P x i j := by
    unfold rest
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨a,b⟩ := mem_erase.mp hk
    simp [kick_apply,a,(mem_erase.mp b).1]
  rw [tensor_split _ _ h,e,Pi.add_apply,Pi.add_apply,kick_left _ _ _ h,kick_right _ _ _ h,
    ← sub_eq_add_neg]
  rfl

theorem relGrad_tensor (h : i ≠ j) (d : Profile P.val) :
    relGrad i j (P.tensor n).val x =
      fun a => rest P x i j * pairGrad P.val (x i) (x j) a := by
  funext a
  have p := dir_comp (basis a) 0 (kick i j) (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x) ((d.tensor_smooth n).differentiable (by decide))
  rw [shifted_split P x h,map_zero,add_zero] at p
  change dir (kick i j (basis a)) (P.tensor n).val x = _
  rw [← p,dir_mul _ _ (differentiable_const (rest P x i j))
    ((dualShift_smooth _ _ d.smooth).differentiable (by decide)),dualShift_first _ _ d.smooth]
  simp [dir]

theorem relHess_tensor (h : i ≠ j) (d : Profile P.val) :
    relHess i j (P.tensor n).val x =
      fun a b => rest P x i j * pairHess P.val (x i) (x j) a b := by
  funext a b
  have p := dd_comp (basis a) (basis b) 0 (kick i j)
    (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x)
    (by fun_prop) (d.tensor_smooth n)
  rw [shifted_split P x h,map_zero,add_zero] at p
  change dd (kick i j (basis a)) (kick i j (basis b)) (P.tensor n).val x = _
  have k : ContDiff ℝ 2 (fun _ : Velocity => rest P x i j) := contDiff_const
  rw [← p,dd_mul _ _ _ k (dualShift_smooth _ _ d.smooth),dualShift_second _ _ d.smooth,
    ← dir_dir _ _ _ k]
  have e (v : Velocity) : dir v (fun _ => rest P x i j) = fun _ => 0 :=
    funext fun _ => by simp [dir]
  rw [e,e]
  simp [dir]

theorem master_tensor (γ : ℝ) (d : Profile P.val) :
    landauMaster γ n (P.tensor n).val x =
      (∑ i, ∑ j, if i = j then 0 else
        rest P x i j * raw γ P.val (x i) (x j)) / (2 * (n:ℝ)) := by
  unfold landauMaster
  refine congrArg (· / (2 * (n:ℝ))) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases h : i = j
  · subst j
    simp [pairOp,contract,dot]
  · rw [ite_eq_right h,relGrad_tensor _ _ h d,
      relHess_tensor _ _ h d,scale_pairOp]
    rfl

end KacLandau
end
