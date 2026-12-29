import KacLandau.HierarchyFinite
import KacLandau.Regular
import KacLandau.BackwardEquation

/-!
# Product tests for the weighted marginals of §4

Use a smooth rapidly decreasing probability density gᵢ at each retained
label and the moving reference density at every other label. This gives
a fixed testing law for all the terms of the alternating sum.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy
open Cluster
variable {N : ℕ}

abbrev Factors (N : ℕ) := Fin N → PDF Velocity

def product (g : Factors N) : PDF (Config N) where
  val x := ∏ i, g i (x i)
  meas := measurable_fun_prod _ fun i _ => (g i).meas.comp (measurable_pi_apply i)
  nonneg x := prod_nonneg fun i _ => (g i).nonneg _
  int := Integrable.fintype_prod (μ := fun _ => volume) fun i => (g i).int
  mass := by
    rw [volume_pi, integral_fintype_prod_eq_prod (fun i => (g i).val)]
    simp [PDF.mass]

theorem product_law (g : Factors N) :
    (product g).prob = Measure.pi (fun i => (g i).prob) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [(product g).apply (MeasurableSet.univ_pi hs)]
  simp_rw [PDF.apply _ (hs _)]
  change ENNReal.ofReal (∫ x in Set.univ.pi s, ∏ i, g i (x i)) = _
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i => (g i).val),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (g i).nonneg)]

def mix (g : Factors N) (s : Labels N) (P : PDF Velocity) : Factors N :=
  fun i => if i ∈ s then g i else P

theorem marginal_test (g : Factors N) (s : Labels N) (P : PDF Velocity)
    (Φ : Test (Config N)) :
    (∫ x, marginal P.prob Φ.val s x ∂(product g).prob) =
      pair (product (mix g s P)).val Φ := by
  have mp : MeasurePreserving (fun z : Config N × Config N => splice s z.1 z.2)
      ((product g).prob.prod (law N P.prob)) (product (mix g s P)).prob := by
    rw [product_law, product_law]
    let r (i : Fin N) (z : Velocity × Velocity) := if i ∈ s then z.1 else z.2
    have v (i) : MeasurePreserving (r i) ((g i).prob.prod P.prob) (mix g s P i).prob := by
      by_cases h : i ∈ s
      · simpa only [r, mix, h, ↓reduceIte] using
          (measurePreserving_fst (μ := (g i).prob) (ν := P.prob))
      · simpa only [r, mix, h, ↓reduceIte] using
          (measurePreserving_snd (μ := (g i).prob) (ν := P.prob))
    exact (measurePreserving_pi _ _ v).comp
      (measurePreserving_arrowProdEquivProdArrow Velocity Velocity (Fin N)
        (fun i => (g i).prob) (fun _ => P.prob)).symm
  have j := Φ.integrable (product (mix g s P)).prob
  have k := mp.integrable_comp_of_integrable j
  simp only [Function.comp_def] at k
  have h := mp_int mp j
  rw [integral_prod _ k, (product (mix g s P)).expect] at h
  exact h

theorem product_domain (g : Factors N) (p : ∀ i, Profile (g i).val)
    {γ : ℝ} (lo : -3 ≤ γ) (hi : γ ≤ 1) : Domain γ (product g).val := by
  choose A c b using fun i => (p i).jetBound (order N)
  let C := ∏ i, 4 * A i
  have hc : 0 ≤ C := prod_nonneg fun i _ => mul_nonneg (by norm_num) (c i)
  have j (x : Config N) : JetBound (product g).val x (C / scale x ^ order N) := by
    refine (JetBound.prod (x := x) (f := fun i y => g i (y i))
      (W := fun i => A i / size (x i) ^ order N) univ fun i => JetBound.proj i (b i _)).le ?_
    simp only [← mul_div_assoc, prod_div_distrib, prod_pow]
    exact div_le_div_of_nonneg_left hc (pow_pos (scale_pos _) _)
      (pow_le_pow_left₀ (scale_pos _).le (sum_kinetic_prod x univ) _)
  refine domain_of_orbits lo hi (product g).int fun l =>
    ⟨C,hc,fun x => ⟨_,_,chain_twice l _ x (j x).smooth,fun u => ?_⟩⟩
  simpa only [orbit,scale,scale_hit_energy,norm_rel_hit] using
    curvature_bound l (product g).val (hit l u x) (j _).norm₁ (j _).norm₂

def mixedDot (g : Factors N) (s : Labels N) (P : PDF Velocity) (a : Velocity → ℝ)
    (x : Config N) :=
  ∑ i, (∏ j ∈ univ.erase i, mix g s P j (x j)) * (if i ∈ s then 0 else a (x i))

end KacLandau.Hierarchy
end
