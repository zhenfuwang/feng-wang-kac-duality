import KacLandau.HierarchyIdentifyIterate

/-! # Sampling a mixed adjoint in either retained row -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

variable {U : ℝ → Config R → ℝ}

theorem edge_ae (r : Reference γ f a) (ht : 0 < t)
    (h : ∀ y, 0 < f t y) (m : ∀ j, Profile (g j).val) (k : ∀ j, HasCompactSupport (g j).val)
    (he : Function.Injective e) (hp : ∀ j, e j ≠ p)
    (eq : ∀ x, U t x = quotient (f t) g (x ∘ e)) (c : ContDiff ℝ 2 (U t))
    (i : Fin (n+1)) :
    Rows.adjoint γ f a p q U (.edge (e i) p) t =ᵐ[law R (f t).prob]
      kernel γ (f t) g i ∘ sample p e i := by
  rw [← PDF.prob_tensor]
  filter_upwards [((f t).tensor R).ac.ae_le
    (Rows.adjoint_edge r ht p q c (e i) p)] with x hx
  exact mul_left_cancel₀ (tensor_pos h x).ne'
    (hx.symm.trans (edge_formula (r.spatial ht) h m k he hp eq c i x))

theorem kernel_int (s : Spatial γ P.val) (m : ∀ j, Profile (g j).val)
    (he : Function.Injective e) (hp : ∀ j, e j ≠ p) (i : Fin (n+1)) {J : Config R → ℝ}
    (a : J =ᵐ[law R P.prob] kernel γ P g i ∘ sample p e i)
    (b : Integrable J (law R P.prob)) :
    Integrable (kernel γ P g i) (measure P n) :=
  ((sampling P he hp i).integrable_comp
    (kernel_meas m s.toProfile γ i).aestronglyMeasurable).mp (b.congr a)

theorem sampled_int {J : Config R → ℝ} {z : Sample n → ℝ} {y : Config R → ℝ}
    (he : Function.Injective e) (hp : ∀ j, e j ≠ p) (i : Fin (n+1))
    (a : J =ᵐ[law R P.prob] kernel γ P g i ∘ sample p e i)
    (k : Integrable (kernel γ P g i) (measure P n))
    (m : MemLp z 2 (measure P n)) (b : ∀ x, |z x| ≤ A)
    (r : ∀ x, y x = z (sample p e i x)) :
    Integrable (fun x => z x * kernel γ P g i x) (measure P n) ∧
    (∫ x, y x * J x ∂law R P.prob) = ∫ x, z x * kernel γ P g i x ∂measure P n := by
  have d : Integrable (fun x => z x * kernel γ P g i x) (measure P n) :=
    (k.norm.const_mul A).mono' (m.aestronglyMeasurable.mul k.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))
  refine ⟨d,Eq.trans ?_ (mp_int (sampling P he hp i) d)⟩
  exact integral_congr_ae (a.mono (fun x hx => by simp only [hx,r,Function.comp_apply]))

end KacLandau.Hierarchy.Exchange.Identify
end
