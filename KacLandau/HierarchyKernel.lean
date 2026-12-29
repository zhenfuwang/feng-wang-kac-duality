import KacLandau.HierarchyPairs
import KacLandau.DirectedKernel

/-!
# The external contraction in the finite hierarchy

On the hidden coordinates the mixed product has the two reference
factors needed in the ordered kernel identity. The calculation keeps
the remaining factors arbitrary and does not divide by a density on
its zero set.
-/

noncomputable section
open MeasureTheory Finset
namespace KacLandau.Hierarchy

variable {N : ℕ} {γ t : ℝ} {g : Factors N} {s : Labels N} {i j : Fin N}
    {f : Curve} {a : ScalarField}

theorem hidden_edge (h : Reference γ f a) (ht : 0 < t) (p : ∀ i, Profile (g i).val)
    (hi : i ∈ sᶜ) (hj : j ∈ sᶜ) (ne : i ≠ j) :
    ∀ᵐ x : Config N, edgeAction γ (product (mix g s (f t))).val i j x =
      product (mix g s (f t)) x * ratio γ (f t) (x i,x j) := by
  let G := mix g s (f t)
  have v (r) : Profile (G r).val := by
    unfold G mix
    split
    · exact p r
    exact h.profile ht
  have d := product_smooth G v
  have b := h.profile ht
  have a' := pair_ae ne (p := fun z => (f t z.1 * f t z.2) * ratio γ (f t) z =
    raw γ (f t).val z.1 z.2) (h.support ht)
  filter_upwards [a'] with x hx
  let R (y : Config N) := ∏ r ∈ (univ.erase i).erase j, G r (y r)
  have e (y : Config N) : product G y = R y * (f t (y i) * f t (y j)) := by
    change (∏ r, G r (y r)) = _
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
    rw [show G i = f t from ite_eq_right (mem_compl.mp hi),
      show G j = f t from ite_eq_right (mem_compl.mp hj)]
    unfold R
    ring
  have shift : (fun z => product G (x + kick i j z)) =
      fun z => R x * dualShift (f t).val (x i) (x j) z := by
    funext z
    have r : R (x + kick i j z) = R x := by
      refine prod_congr rfl fun u hu => ?_
      obtain ⟨r,l⟩ := mem_erase.mp hu
      simp [kick_apply,r,(mem_erase.mp l).1]
    rw [e,r,Pi.add_apply,Pi.add_apply,kick_left _ _ _ ne,kick_right _ _ _ ne,← sub_eq_add_neg]
    rfl
  have first : relGrad i j (product G).val x =
      fun l => R x * pairGrad (f t).val (x i) (x j) l := by
    funext l
    have q := dir_comp (basis l) 0 (kick i j)
      (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x) (d.differentiable (by decide))
    rw [shift,map_zero,add_zero] at q
    change dir (kick i j (basis l)) (product G).val x = _
    rw [← q,dir_mul _ _ (differentiable_const (R x))
      ((dualShift_smooth _ _ b.smooth).differentiable (by decide)),dualShift_first _ _ b.smooth]
    simp [dir]
  have second : relHess i j (product G).val x =
      fun l m => R x * pairHess (f t).val (x i) (x j) l m := by
    funext l m
    have q := dd_comp (basis l) (basis m) 0 (kick i j)
      (fun y => ((kick i j).hasFDerivAt (x := y)).const_add x) (by fun_prop) d
    rw [shift,map_zero,add_zero] at q
    change dd (kick i j (basis l)) (kick i j (basis m)) (product G).val x = _
    have k : ContDiff ℝ 2 (fun _ : Velocity => R x) := contDiff_const
    rw [← q,dd_mul _ _ _ k (dualShift_smooth _ _ b.smooth),dualShift_second _ _ b.smooth,
      ← dir_dir _ _ _ k]
    have u (v : Velocity) : dir v (fun _ => R x) = fun _ => 0 :=
      funext fun _ => by simp [dir]
    rw [u,u]
    simp [dir]
  change edgeAction γ (product G).val i j x = product G x * _
  change f t (x i) * f t (x j) * ratio γ (f t) (x i,x j) = _ at hx
  rw [edgeAction,first,second,scale_pairOp,e,mul_assoc,hx]
  rfl

def hiddenKernel (γ : ℝ) (P : PDF Velocity) (a : Velocity → ℝ) (s : Labels N)
    (x : Config N) :=
  ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, if i = j then 0 else directedKernel γ P a (x i,x j)

theorem external_identity (h : Reference γ f a) (ht : 0 < t)
    (p : ∀ i, Profile (g i).val) (s : Labels N) :
    ∀ᵐ x : Config N, product (mix g s (f t)) x * hiddenKernel γ (f t) (a t) s x =
      ((sᶜ.card : ℝ) - 1) * mixedDot g s (f t) (a t) x -
      (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, edgeAction γ (product (mix g s (f t))).val i j x) / 2 := by
  let G := mix g s (f t)
  have l : ∀ᵐ x : Config N, ∀ i ∈ sᶜ, ∀ j ∈ sᶜ, i ≠ j →
      edgeAction γ (product G).val i j x = product G x * ratio γ (f t) (x i,x j) := by
    simp only [ae_all_iff]
    exact fun _ hi _ hj ne => hidden_edge h ht p hi hj ne
  filter_upwards [l] with x hx
  let u (i : Fin N) := product G x * score (f t) (a t) (x i)
  let V (i j : Fin N) := product G x *
    (if i = j then 0 else directedKernel γ (f t) (a t) (x i,x j))
  let E (i j : Fin N) := edgeAction γ (product G).val i j x
  have m : mixedDot g s (f t) (a t) x = ∑ i ∈ sᶜ, u i := by
    unfold mixedDot
    rw [← sum_add_sum_compl s]
    have e : ∀ i ∈ s, (∏ j ∈ univ.erase i, mix g s (f t) j (x j)) *
        (if i ∈ s then 0 else a t (x i)) = 0 := fun i hi => by simp [hi]
    rw [sum_eq_zero e,zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (mem_compl.mp hi)]
    change (∏ j ∈ univ.erase i, G j (x j)) * _ =
      (∏ j, G j (x j)) * score (f t) (a t) (x i)
    rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,
      show G i = f t from ite_eq_right (mem_compl.mp hi),h.supp ht]
  have e (i) (hi : i ∈ sᶜ) (j) (hj : j ∈ sᶜ) :
      (V i j + V j i) / 2 = (u i + u j - E i j) / 2 - if i = j then u i else 0 := by
    by_cases a' : i = j
    · subst j
      simp [V,E,edgeAction,pairOp,contract,dot]
    dsimp only [V,E,u]
    rw [ite_eq_right a',ite_eq_right (Ne.symm a'),ite_eq_right a',hx _ hi _ hj a',
      ← mul_add,mul_div_assoc,directedKernel_symm,collisionKernel,centeredKernel]
    ring
  rw [m,hiddenKernel]
  change product G x * _ = _
  simp only [mul_sum]
  have z : (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, V i j) =
      ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, (V i j + V j i) / 2 := by
    simp only [← sum_div,sum_add_distrib]
    rw [sum_comm (f := fun i j => V j i)]
    ring
  change (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, V i j) = _ - (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, E i j) / 2
  rw [z,sum_congr rfl (fun i hi => sum_congr rfl (e i hi))]
  simp only [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_ite_eq]
  rw [sum_congr (s₁ := sᶜ) (f := fun i => if i ∈ sᶜ then u i else 0) rfl
    (fun i hi => ite_eq_left hi)]
  ring

theorem external_kernel (h : Reference γ f a) (ht : 0 < t)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : ∀ i, Profile (g i).val)
    (s : Labels N) (W : Test (Config N)) :
    externalBlock (L γ g (f t) W) (D g (f t) (a t) W) s =
      (∫ x, hiddenKernel γ (f t) (a t) s x * W x ∂(product (mix g s (f t))).prob) /
        ((sᶜ.card : ℝ) * (sᶜ.card - 1 : ℝ)) := by
  let G := mix g s (f t)
  have v (r) : Profile (G r).val := by
    unfold G mix
    split
    · exact p r
    exact h.profile ht
  let E := edgeAction γ (product G).val
  have b : ∀ i j, Integrable (E i j) :=
    (product_domain G v lo hi).edge_integrable (product_smooth _ v)
  let Y (x) := ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, E i j x
  have d : Integrable Y := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => b i j
  have k : blockSum (L γ g (f t) W s) sᶜ sᶜ = pair Y W :=
    ((pair_sum sᶜ W (fun i x => ∑ j ∈ sᶜ, E i j x)
      (fun i => integrable_finsetSum _ fun j _ => b i j)).trans
        (sum_congr rfl fun i _ => pair_sum sᶜ W (E i) (b i))).symm
  rw [externalBlock,k,PDF.expect]
  congr 1
  have u := W.mul (mixed_time g s h.toRegular ht).1
  rw [D,pair,pair,← integral_const_mul,← integral_div,← integral_sub (u.const_mul _)
    ((W.mul d).div_const _)]
  refine integral_congr_ae ?_
  filter_upwards [external_identity h ht p s] with x hx
  rw [← mul_assoc (product _ x),hx]
  unfold Y E G
  ring

end KacLandau.Hierarchy
end
