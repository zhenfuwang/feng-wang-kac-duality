import KacLandau.HierarchyIdentifySlices

/-! # Factorization of the mixed adjoint on the retained velocities -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

open Rows

abbrev Sample (n : ℕ) := (Velocity × Velocity) × Config n

def sample (p : Fin R) (e : Fin (n+1) → Fin R) (i : Fin (n+1)) (x : Config R) : Sample n :=
  ((x p,x (e i)),(x ∘ e) ∘ i.succAbove)

def kernel (γ : ℝ) (P : PDF Velocity) (g : Factors (n+1)) (i : Fin (n+1)) (z : Sample n) :=
  mixedRaw γ (part P g i z.2) P.val z.1.2 z.1.1 / (P z.1.2 * P z.1.1)

theorem test_prefix {U : Config R → ℝ} (le : n ≤ R) {g : Factors n} (h : ∀ x, 0 < P x)
    (r : ∀ x, U x * P.tensor R x = product (mix (Bridge.extend g P R) (prefixSet n R) P) x)
    (x : Config R) :
    U x = product g (x ∘ Fin.castLE le) / P.tensor n (x ∘ Fin.castLE le) := by
  apply mul_right_cancel₀ (tensor_pos h x).ne'
  rw [r]
  exact (patch_factor g P P le x _ (div_mul_cancel₀ _ (tensor_pos h _).ne')).symm

theorem edge_formula {U : Config R → ℝ} (d : Spatial γ P.val)
    (h : ∀ y, 0 < P y) (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (he : Function.Injective e) (hp : ∀ i, e i ≠ p)
    (r : ∀ x, U x = quotient P g (x ∘ e)) (c : ContDiff ℝ 2 U)
    (i : Fin (n+1)) (x : Config R) :
    edgeAction γ (fun y => U y * P.tensor R y) (e i) p x =
      P.tensor R x * kernel γ P g i (sample p e i x) := by
  let C (y : Config R) := ∏ j ∈ (Finset.univ.erase (e i)).erase p, P (y j)
  have L (y : Config R) : P.tensor R y = C y * (P (y (e i)) * P (y p)) := by
    rw [PDF.tensor_apply,← mul_prod_erase _ _ (Finset.mem_univ (e i)),
      ← mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(hp i).symm,Finset.mem_univ p⟩)]
    unfold C
    ring
  let X (y : Config R) := (y ∘ e) ∘ i.succAbove
  have J (y : Config R) : U y * P.tensor R y =
      C y * (part P g i (X y) (y (e i)) * P (y p)) := by
    rw [r,L,← part_eq h]
    have l : i.insertNth (y (e i)) (X y) = y ∘ e := Fin.insertNth_self_removeNth i (y ∘ e)
    rw [l]
    ring
  have shift : (fun z => U (x + kick (e i) p z) * P.tensor R (x + kick (e i) p z)) =
      fun z => C x * (part P g i (X x) (x (e i)+z) * P (x p-z)) := by
    funext z
    have b : C (x + kick (e i) p z) = C x := by
      refine prod_congr rfl fun j hj => ?_
      obtain ⟨u,w⟩ := Finset.mem_erase.mp hj
      simp [kick_apply,u,(Finset.mem_erase.mp w).1]
    have a : X (x + kick (e i) p z) = X x := by
      funext j
      simp [X,kick_apply,he.ne (i.succAbove_ne j),hp]
    rw [J,a,b,Pi.add_apply,Pi.add_apply,kick_left _ _ _ (hp i),kick_right _ _ _ (hp i),
      ← sub_eq_add_neg]
  rw [shifted_edge (part_profile d m k i (X x)).smooth d.smooth (c.mul (d.tensor_smooth R))
    x (e i) p shift,L]
  change C x * _ = C x * (P (x (e i)) * P (x p)) * (_ / (P (x (e i)) * P (x p)))
  rw [mul_assoc,mul_div_cancel₀ _ (mul_pos (h _) (h _)).ne']
  rfl

theorem kernel_meas (m : ∀ j, Profile (g j).val) (s : Profile P.val)
    (γ : ℝ) (i : Fin (n+1)) : Measurable (kernel γ P g i) := by
  let c := fun x => rest g i x / P.tensor n x
  have rm : Measurable (rest g i) := by
    unfold rest
    exact measurable_fun_prod _ fun j _ => (g (i.succAbove j)).meas.comp (measurable_pi_apply j)
  have cm : Measurable c := rm.div (P.tensor n).meas
  have r (x : Config n) (y : Velocity) (j : Axis) :
      grad (part P g i x) y j = c x * grad (g i).val y j := by
    unfold grad part
    rw [dir_mul _ _ (differentiable_const _) (m i).diff]
    simp [dir,c]
  have l (x : Config n) (y : Velocity) (j k : Axis) :
      hess (part P g i x) y j k = c x * hess (g i).val y j k := by
    unfold hess part
    have d : ContDiff ℝ 2 (fun _ : Velocity => c x) := contDiff_const
    rw [dd_mul _ _ _ d (m i).smooth,← dir_dir _ _ _ d]
    have u (v : Velocity) : dir v (fun _ => c x) = fun _ => 0 := funext fun _ => by simp [dir]
    rw [u,u]
    simp [dir]
  have mg (j) := ((m i).grad j).cont.measurable
  have mh (j k) := ((m i).hess j k).cont.measurable
  have pg (j) := (s.grad j).cont.measurable
  have ph (j k) := (s.hess j k).cont.measurable
  have pp := P.meas
  have gp := (g i).meas
  unfold kernel mixedRaw pairOp contract dot
  simp only [mixedPairHess,mixedPairGrad,r,l]
  change Measurable (fun z : Sample n => _)
  have q : Measurable (fun z : Sample n => part P g i z.2 z.1.2) :=
    (cm.comp measurable_snd).mul ((g i).meas.comp (measurable_snd.comp measurable_fst))
  fun_prop

end KacLandau.Hierarchy.Exchange.Identify
end
