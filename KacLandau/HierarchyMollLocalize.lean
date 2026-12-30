import KacLandau.HierarchyMollCut

/-! # From local square integrability to the compactly supported equation

On the region of localization any uniformly elliptic Lipschitz
extension of the matrix may be used. The first and zeroth order
terms from the cutoff involve the original matrix only.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G : ℝ → Config n → ℝ} {A H : ι → ι → ℝ → Config n → ℝ}
    {χ : Config n → ℝ} {e : ι → Config n}

theorem Field.add (u₁ : Field T u) (u₂ : Field T G) :
    Field T (fun t x => u t x + G t x) :=
  ⟨u₁.joint.add u₂.joint,u₁.lp.add u₂.lp,fun t => (u₁.int t).add (u₂.int t)⟩

theorem Field.sub (u₁ : Field T u) (u₂ : Field T G) :
    Field T (fun t x => u t x - G t x) :=
  ⟨u₁.joint.sub u₂.joint,u₁.lp.sub u₂.lp,fun t => (u₁.int t).sub (u₂.int t)⟩

theorem Field.sum {Y : ι → ℝ → Config n → ℝ} (p : ∀ i, Field T (Y i)) :
    Field T (fun t x => ∑ i, Y i t x) :=
  ⟨Finset.measurable_fun_sum _ fun i _ => (p i).joint,
    memLp_finsetSum _ fun i _ => (p i).lp,
    fun t => integrable_finsetSum _ fun i _ => (p i).int t⟩

structure LocalField (T : ℝ) (u : ℝ → Config n → ℝ) : Prop where
  slices : ∀ t, LocallyIntegrable (u t) volume
  on_compact : ∀ ψ : Config n → ℝ, Continuous ψ → HasCompactSupport ψ →
    Field T (fun t x => ψ x * u t x)

def cutFirst (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (χ : Config n → ℝ) (u : ℝ → Config n → ℝ) (i : ι) (t : ℝ) :=
  edge e (fun k j => A k j t) χ (u t) i

def cutSource (e : ι → Config n) (A : ι → ι → ℝ → Config n → ℝ)
    (χ : Config n → ℝ) (G u : ℝ → Config n → ℝ) (t : ℝ) :=
  interior e (fun i j => A i j t) χ (G t) (u t)

theorem Equation.cut (q : Equation e T A 0 G u)
    (d : ContDiff ℝ 2 χ) (k : HasCompactSupport χ)
    (a : ∀ i j, LocalField T (fun t x => A i j t x * u t x)) (g : LocalField T G)
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x) :
    Equation e T H (cutFirst e A χ u) (cutSource e A χ G u) (fun t x => χ x * u t x) := by
  intro ψ h p
  have eq (t) : (∫ x, χ x * u t x * ψ x) = ∫ x, u t x * (χ x * ψ x) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  have r (t) : action e (fun i j => H i j t) (fun i => cutFirst e A χ u i t)
      (cutSource e A χ G u t) (fun x => χ x * u t x) ψ =
      action e (fun i j => A i j t) 0 (G t) (u t) (fun x => χ x * ψ x) := by
    rw [action_cut e d k h p (fun i j => (a i j).slices t) (g.slices t)]
    have m (i j x) : H i j t x * (χ x * u t x) = A i j t x * (χ x * u t x) := by
      by_cases y : χ x = 0
      · simp [y]
      rw [extA i j t x y]
    simp only [action,m,cutFirst,cutSource]
  simp only [eq,r]
  exact q _ (d.mul h) k.mul_right

theorem Equation.localize (q : Equation e T A 0 G u)
    (d : ContDiff ℝ 2 χ) (k : HasCompactSupport χ)
    (p : LocalField T u) (a : ∀ i j, LocalField T (fun t x => A i j t x * u t x))
    (g : LocalField T G) (tp : 0 < T) (kp : 0 < κ)
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x)
    (lip : ∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (H i j t))
    (ell : ∀ᵐ t ∂times T, Elliptic κ (fun i j => H i j t)) :
    Local e T κ C H (cutFirst e A χ u) (cutSource e A χ G u) (fun t x => χ x * u t x) := by
  refine ⟨tp,kp,p.on_compact _ d.continuous k,ae_of_all _ (fun _ => k.mul_right),?_,lip,ell,
    ?_,?_,q.cut d k a g extA⟩
  · intro i j
    have y : (fun t x => H i j t x * (χ x * u t x)) =
        (fun t x => χ x * (A i j t x * u t x)) := by
      funext t x
      by_cases s : χ x = 0
      · simp [s]
      rw [extA i j t x s]
      ring
    rw [y]
    exact (a i j).on_compact _ d.continuous k
  · have l (m i j) := (a i j).on_compact _ (dir_d (e m) d).continuous (dir_compact _ k)
    exact fun i => Field.sum fun j => (l j i j).add (l j j i)
  exact (g.on_compact _ d.continuous k).sub (Field.sum fun i => Field.sum fun j =>
    (a i j).on_compact _ (dd_test d k (e i) (e j)).1 (dd_test d k _ _).2)

end KacLandau.Hierarchy.Bridge.Moll
end
