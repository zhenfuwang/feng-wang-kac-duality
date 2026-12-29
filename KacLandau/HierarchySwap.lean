import KacLandau.HierarchyEnvelope

/-! # Symmetrization on the retained slots of the finite cumulant -/

noncomputable section
open MeasureTheory Set
namespace KacLandau.Hierarchy.Rows
open Compactness Cluster

variable {R N n : ℕ} {ν : Measure Velocity} [IsProbabilityMeasure ν] {i j : Fin R}
    {g : Config N → ℝ} {B : ℝ}

structure SymmetricSlice (w : Config n → ℝ) : Prop where
  meas : Measurable w
  bound : ∃ C, ∀ x, |w x| ≤ C
  swap : ∀ i j x, w (x ∘ Equiv.swap i j) = w x

theorem projected_slice (ν : Measure Velocity) [IsProbabilityMeasure ν]
    (m : Measurable g) (b : ∀ x, |g x| ≤ B) (s : ∀ (ρ : Perm N) x, g (x ∘ ρ) = g x) (n : ℕ) :
    SymmetricSlice (projected ν g n) := by
  by_cases e : n ≤ N
  · let l := Fin.castLE e
    let t := Finset.univ.image l
    refine ⟨?_,⟨t.powerset.card * B,fun x => ?_⟩,?_⟩
    · change Measurable (fun x => projected ν g n x)
      simp only [projected,dite_eq_left e]
      refine (cumulant_meas ν m t).comp (Measurable.of_eval fun a => ?_)
      by_cases h : a.val < n
      · simpa only [Compactness.extend,h,↓reduceDIte] using
          (measurable_pi_apply (X := fun _ : Fin n => Velocity) ⟨a.val,h⟩)
      simp only [Compactness.extend,h,↓reduceDIte]
      exact measurable_const
    · rw [projected,dite_eq_left e]
      exact cumulant_bound ν m b _ _
    intro i j x
    let ρ := Equiv.swap (l i) (l j)
    have y : Compactness.extend N x ∘ l = x := by
      funext a
      simp [Compactness.extend,l]
    have u : (Compactness.extend N x ∘ ρ) ∘ l = x ∘ Equiv.swap i j := by
      rw [Function.comp_assoc,(Fin.castLE_injective e).swap_comp,← Function.comp_assoc,y]
    have b' : t.image ρ = t := by
      unfold t ρ l
      rw [Finset.image_image,(Fin.castLE_injective e).swap_comp,← Finset.image_image,
        show Finset.univ.image (Equiv.swap i j) = Finset.univ by
          exact Finset.image_univ_of_surjective (Equiv.swap i j).surjective]
    have a := equivariant ν m s ρ t (Compactness.extend N x)
    rw [b'] at a
    rw [← u,projected_comp _ e,← a,projected,dite_eq_left e]
  rw [show projected ν g n = fun _ => 0 by funext x; simp [projected,e]]
  exact ⟨measurable_const,⟨0,fun _ => (abs_zero).le⟩,fun _ _ _ => rfl⟩

variable {u : Labels R} {w : Config u.card → ℝ} {J : Config R → ℝ}

theorem SymmetricSlice.pair (a : SymmetricSlice w) (m : Integrable J (law R ν)) :
    Integrable (fun x => w (x ∘ slot u) * J x) (law R ν) := by
  obtain ⟨C,c⟩ := a.bound
  refine (m.norm.const_mul C).mono' (((a.meas.comp (mp_block ν (slot_inj u)).measurable
    ).aestronglyMeasurable).mul m.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (c _) (norm_nonneg _)

theorem SymmetricSlice.project (a : SymmetricSlice w) (m : Integrable J (law R ν)) :
    (∫ x, w x * Rows.project ν u J x ∂law u.card ν) =
      ∫ x, w (x ∘ slot u) * J x ∂law R ν := by
  have b := a.pair m
  rw [← mp_int (mp_fill u) b]
  erw [integral_prod _ ((mp_fill u).integrable_comp_of_integrable b)]
  simp only [Rows.project,Function.comp_apply,fill_slot,integral_const_mul]

def sym (i j : Fin R) (J : Config R → ℝ) (x : Config R) :=
  (J x + J (x ∘ Equiv.swap i j)) / 2

theorem SymmetricSlice.sym (a : SymmetricSlice w) (m : Integrable J (law R ν))
    (hi : i ∈ u) (hj : j ∈ u) :
    (∫ x, w (x ∘ slot u) * Rows.sym i j J x ∂law R ν) =
      ∫ x, w (x ∘ slot u) * J x ∂law R ν := by
  let ρ := Equiv.swap i j
  let b := (u.orderIsoOfFin rfl).symm ⟨i,hi⟩
  let c := (u.orderIsoOfFin rfl).symm ⟨j,hj⟩
  have y : ρ ∘ slot u = slot u ∘ Equiv.swap b c := by
    have e := (slot_inj u).swap_comp b c
    simpa only [b,c,slot,OrderIso.apply_symm_apply] using e
  have d := mp_block ν ρ.injective
  have f := a.pair m
  have e := mp_int d f
  have z (x : Config R) : w ((x ∘ ρ) ∘ slot u) = w (x ∘ slot u) := by
    rw [Function.comp_assoc,y,← Function.comp_assoc,a.swap]
  simp only [z] at e
  simp only [Rows.sym,← mul_div_assoc,mul_add,integral_div]
  erw [integral_add f (a.pair (d.integrable_comp_of_integrable m)),e]
  ring

end KacLandau.Hierarchy.Rows
end
