import KacLandau.HierarchyPatchAverage

/-! # Uniqueness with merely measurable level energies

A bound by the tail integral already suffices. Clip that primitive at
the uniform energy bound. The resulting continuous majorants satisfy the
increment inequalities of the characteristic argument, so neither a
continuous representative of the original energy nor pointwise terminal
data are needed.
-/

noncomputable section
open MeasureTheory Set Filter
namespace KacLandau.Hierarchy.Bridge

variable {T B : ℝ} {Λ : ℝ → ℝ} {E : ℕ → ℝ → ℝ}

def growthCost (Λ : ℝ → ℝ) (E : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  Λ t * ((3*n+2)*E n t + (n+2)*E (n+2) t)

theorem measurable_energy_uniqueness (bp : 0 ≤ B)
    (cap : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), E n t ∈ Icc 0 B)
    (lp : ∀ t ∈ Ioc 0 T, 0 ≤ Λ t) (l : IntegrableOn Λ (Ioc 0 T))
    (i : ∀ n, IntegrableOn (growthCost Λ E n) (Ioc 0 T))
    (e : ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      E n t ≤ ∫ r in Ioc t T, growthCost Λ E n r) :
    ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), E n t = 0 := by
  let H (n : ℕ) (t : ℝ) := ∫ r in Ioc t T, growthCost Λ E n r
  let F (n : ℕ) (t : ℝ) := min B (H n t)
  have dom (n) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), E n t ≤ F n t := by
    filter_upwards [e n,cap n] with t ht ct
    exact le_min ct.2 ht
  have gap (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      H n x = (∫ t in Ioc x y, growthCost Λ E n t) + H n y := by
    have s := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((i n).mono_set (Ioc_subset_Ioc hx hy))
      ((i n).mono_set (Ioc_subset_Ioc (hx.trans hxy) le_rfl))
    rw [Ioc_union_Ioc_eq_Ioc hxy hy] at s
    exact s
  have c (n) : ContinuousOn (F n) (Icc 0 T) := by
    have k : ContinuousOn (fun t => H n 0 - ∫ r in Ioc 0 t, growthCost Λ E n r) (Icc 0 T) :=
      continuousOn_const.sub (intervalIntegral.continuousOn_primitive
        ((integrableOn_Icc_iff_integrableOn_Ioc).mpr (i n)))
    refine continuousOn_const.inf (k.congr fun t ht => ?_)
    exact eq_sub_of_add_eq' (gap n le_rfl ht.1 ht.2).symm
  have fcap (n t) (ht : t ∈ Icc 0 T) : F n t ∈ Icc 0 B := by
    refine ⟨le_min bp (integral_nonneg_of_ae ?_),min_le_left _ _⟩
    have sub := Ioc_subset_Ioc ht.1 (show T ≤ T from le_rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset sub (cap n),
      ae_restrict_of_ae_restrict_of_subset sub (cap (n+2))] with r hr x y
    exact mul_nonneg (lp r (sub hr)) (add_nonneg (mul_nonneg (by positivity) x.1)
      (mul_nonneg (by positivity) y.1))
  have eq (n) : F n T = 0 := by simp [F,H,min_eq_right bp]
  have j : EnergyInequality T F Λ := by
    intro n x y hx hxy hy
    have sub := Ioc_subset_Ioc hx hy
    have d : ContinuousOn (fun t => (3*n+2:ℝ) * F n t + (n+2) * F (n+2) t) (Icc 0 T) :=
      (continuousOn_const.mul (c n)).add (continuousOn_const.mul (c _))
    have k : IntegrableOn (growthCost Λ F n) (Ioc x y) :=
      (l.mono_set sub).mul_continuousOn_of_subset d measurableSet_Ioc isCompact_Icc
        (sub.trans Ioc_subset_Icc_self)
    have nonneg : 0 ≤ ∫ t in Ioc x y, growthCost Λ F n t := by
      refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
      have a := Ioc_subset_Icc_self (sub ht)
      exact mul_nonneg (lp t (sub ht)) (add_nonneg
        (mul_nonneg (by positivity) (fcap n t a).1) (mul_nonneg (by positivity) (fcap _ t a).1))
    have m : (∫ t in Ioc x y, growthCost Λ E n t) ≤ ∫ t in Ioc x y, growthCost Λ F n t := by
      refine integral_mono_ae ((i n).mono_set sub) k ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset sub (dom n),
        ae_restrict_of_ae_restrict_of_subset sub (dom (n+2))] with t ht a b
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
        (mul_le_mul_of_nonneg_left b (by positivity))) (lp t (sub ht))
    change F n x ≤ F n y + ∫ t in Ioc x y, growthCost Λ F n t
    change min B (H n x) ≤ min B (H n y) + ∫ t in Ioc x y, growthCost Λ F n t
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right nonneg))
      ((min_le_right _ _).trans (by rw [gap n hx hxy hy,add_comm]; exact add_le_add_right m _))
  have z := energy_uniqueness c eq fcap lp l j
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioc,dom n,cap n] with t ht a b
  exact le_antisymm (a.trans_eq (z t (Ioc_subset_Icc_self ht) n)) b.1

end KacLandau.Hierarchy.Bridge
end
