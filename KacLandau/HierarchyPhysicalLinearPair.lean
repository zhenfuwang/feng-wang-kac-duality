import KacLandau.HierarchyPhysicalForce

/-! # Linearity in weighted test functions for the ordered pairings

All three terms are independent of the representative chosen for
the test. In the nested integrals the inner equality is used on
almost every section before passing to the outer integral.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness

theorem integral_linear_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    {w y z : X → ℝ} (a : Integrable w μ) (b : Integrable y μ)
    (c : ℝ) (e : z =ᵐ[μ] fun x => c * w x + y x) :
    (∫ x, z x ∂μ) = c * (∫ x, w x ∂μ) + ∫ x, y x ∂μ := by
  rw [integral_congr_ae e,integral_add (a.const_mul c) b,integral_const_mul]

variable {n : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ] {V : Velocity × Velocity → ℝ}

theorem higher_linear {w y z : Config n → ℝ} {d : Config (n+2) → ℝ}
    (v : MemLp V 2 (μ.prod μ)) (r : MemLp d 2 (law (n+2) μ))
    (j : MemLp w 2 (law n μ)) (k : MemLp y 2 (law n μ))
    (c : ℝ) (e : z =ᵐ[law n μ] fun x => c * w x + y x) :
    higherLevel μ V z d = c * higherLevel μ V w d + higherLevel μ V y d := by
  refine integral_linear_ae (higher_integrable v j r) (higher_integrable v k r) c ?_
  have a := section_lp (r.comp_measurePreserving (mp_insert_two μ n))
  filter_upwards [a] with q hq
  let H (x : Config n) := d (prependVelocity q.1 (prependVelocity q.2 x))
  have t : MemLp H 2 (law n μ) := hq
  have m : (∫ x, z x * H x ∂law n μ) =
      c * (∫ x, w x * H x ∂law n μ) + ∫ x, y x * H x ∂law n μ := by
    refine integral_linear_ae (j.integrable_mul t) (k.integrable_mul t) c ?_
    filter_upwards [e] with x hx
    simp only [hx,add_mul,mul_assoc,Pi.mul_apply]
  change V q * (∫ x, z x * H x ∂law n μ) =
    c * (V q * (∫ x, w x * H x ∂law n μ)) + V q * ∫ x, y x * H x ∂law n μ
  rw [m]
  ring

theorem same_linear {u w y z : Config (n+1) → ℝ}
    (v : MemLp V 2 (μ.prod μ)) (i : MemLp u 2 (law (n+1) μ))
    (j : MemLp w 2 (law (n+1) μ)) (k : MemLp y 2 (law (n+1) μ))
    (c : ℝ) (e : z =ᵐ[law (n+1) μ] fun x => c * w x + y x) :
    samePair μ V u z = c * samePair μ V u w + samePair μ V u y := by
  change (∫ q, sameRow μ V u z q ∂μ.prod μ) = _
  refine integral_linear_ae (same_mixed v i j).1 (same_mixed v i k).1 c ?_
  let S (f : Config (n+1) → ℝ) (q : Velocity) (x : Config n) :=
    f (prependVelocity q x)
  have a (f : Config (n+1) → ℝ) (p : MemLp f 2 (law (n+1) μ)) :
      ∀ᵐ q ∂μ, MemLp (S f q) 2 (law n μ) :=
    section_lp (p.comp_measurePreserving (mp_insert μ n))
  have b : ∀ᵐ q ∂μ, S z q =ᵐ[law n μ] fun x => c * S w q x + S y q x :=
    Measure.ae_ae_of_ae_prod ((mp_insert μ n).quasiMeasurePreserving.ae e)
  have f : ∀ᵐ q ∂μ.prod μ, MemLp (S u q.1) 2 (law n μ) ∧
      MemLp (S w q.2) 2 (law n μ) ∧ MemLp (S y q.2) 2 (law n μ) ∧
      S z q.2 =ᵐ[law n μ] fun x => c * S w q.2 x + S y q.2 x :=
    (measurePreserving_fst.quasiMeasurePreserving.ae (a _ i)).and
      (measurePreserving_snd.quasiMeasurePreserving.ae ((a _ j).and ((a _ k).and b)))
  filter_upwards [f] with q hq
  obtain ⟨p,l,m,e'⟩ := hq
  have t : (∫ x, S u q.1 x * S z q.2 x ∂law n μ) =
      c * (∫ x, S u q.1 x * S w q.2 x ∂law n μ) + ∫ x, S u q.1 x * S y q.2 x ∂law n μ := by
    refine integral_linear_ae (p.integrable_mul l) (p.integrable_mul m) c ?_
    filter_upwards [e'] with x hx
    simp only [hx,Pi.mul_apply]
    ring
  unfold S at t
  simp only [sameRow,t]
  ring

end KacLandau.Hierarchy.Exchange.Physical
end
