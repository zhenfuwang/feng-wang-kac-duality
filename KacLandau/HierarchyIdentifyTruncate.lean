import KacLandau.HierarchyIdentifyEquation

/-! # Bounded permutation-invariant approximations to the extracted slices -/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Bridge.Moll
variable {γ M L T t A δ : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}
    {n R : ℕ} {g : Factors (n+1)} {u w : Config (n+1) → ℝ} {v : Levels}
    {d : Config (n+1+2) → ℝ} {e : Fin (n+1) → Fin R} {p q : Fin R} {S : Labels R}
    {b : Velocity → ℝ}

section General
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {V : X → ℝ} {W : ℕ → X → ℝ}

structure Approx (μ : Measure X) (V : X → ℝ) (W : ℕ → X → ℝ) : Prop where
  meas : Measurable V
  lp : MemLp V 2 μ
  restrict : ∀ j, ∃ B, MeasurableSet B ∧ W j = B.indicator V
  converge : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, W j x = V x

namespace Approx

theorem comp {l : Y → X} (s : Approx μ V W) (m : MeasurePreserving l ν μ) :
    Approx ν (V ∘ l) (fun j => W j ∘ l) := by
  refine ⟨s.meas.comp m.measurable,s.lp.comp_measurePreserving m,fun j => ?_,
    m.quasiMeasurePreserving.ae s.converge⟩
  obtain ⟨B,b,e⟩ := s.restrict j
  exact ⟨_,b.preimage m.measurable,by rw [e]; rfl⟩

theorem mem (s : Approx μ V W) (j : ℕ) : MemLp (W j) 2 μ := by
  obtain ⟨_,b,e⟩ := s.restrict j
  rw [e]
  exact s.lp.indicator b

theorem measurable (s : Approx μ V W) (j : ℕ) : Measurable (W j) := by
  obtain ⟨_,b,e⟩ := s.restrict j
  rw [e]
  exact s.meas.indicator b

theorem pair (s : Approx μ V W) {F : X → ℝ} (i : Integrable (fun x => V x * F x) μ) :
    Tendsto (fun j => ∫ x, W j x * F x ∂μ) atTop (𝓝 (∫ x, V x * F x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun j => ?_) i.norm (fun j => ?_) ?_
  · obtain ⟨B,b,e⟩ := s.restrict j
    rw [show (fun x => W j x * F x) = B.indicator (fun x => V x * F x) by
      rw [e]; funext x; by_cases h : x ∈ B <;> simp [h]]
    exact (i.indicator b).aestronglyMeasurable
  · obtain ⟨B,_,e⟩ := s.restrict j
    exact ae_of_all _ fun x => by by_cases h : x ∈ B <;> simp [h,e]; positivity
  filter_upwards [s.converge] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun j hj => by simp only [hj])

end Approx
end General

def fixed (u : Config n → ℝ) : Set (Config n) :=
  {x | ∀ σ : Perm n, u (x ∘ σ) = u x}

def truncSet (u : Config n → ℝ) (j : ℕ) := fixed u ∩ {x | |u x| ≤ j}

def truncate (v : Levels) (j : ℕ) : Levels :=
  fun n t => (truncSet (v n t) j).indicator (v n t)

theorem trunc_meas {u : Config n → ℝ} (m : Measurable u) (j : ℕ) :
    MeasurableSet (truncSet u j) := by
  unfold truncSet fixed
  refine MeasurableSet.inter ?_ (measurableSet_le (continuous_abs.measurable.comp m) measurable_const)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun σ => measurableSet_eq_fun
    (m.comp (mp_block (Equilibrium.law.prob) σ.injective).measurable) m

theorem trunc_slice (m : Measurable (v n t)) (j : ℕ) :
    Rows.SymmetricSlice (truncate v j n t) := by
  refine ⟨m.indicator (trunc_meas m j),⟨j,fun x => ?_⟩,fun k l x => ?_⟩
  · by_cases e : x ∈ truncSet (v n t) j
    · rw [truncate,indicator_of_mem e]
      exact e.2
    simp [truncate,e]
  let ρ := Equiv.swap k l
  have a (x : Config n) (h : x ∈ truncSet (v n t) j) : (x ∘ ρ) ∈ truncSet (v n t) j := by
    have q := h.1 ρ
    exact ⟨fun σ => (h.1 (ρ * σ)).trans q.symm,by change |v n t (x ∘ ρ)| ≤ j; rw [q]; exact h.2⟩
  by_cases e : x ∈ truncSet (v n t) j
  · exact (Set.indicator_of_mem (a x e) _).trans ((e.1 ρ).trans
      (Set.indicator_of_mem e _).symm)
  have b : x ∘ ρ ∉ truncSet (v n t) j := fun h => e (by
    have d : (x ∘ ρ) ∘ ρ = x := by funext i; simp [ρ]
    simpa only [d] using a _ h)
  exact (Set.indicator_of_notMem b _).trans (Set.indicator_of_notMem e _).symm

theorem trunc_approx (m : Measurable (v n t)) (i : MemLp (v n t) 2 (law n P.prob))
    (s : ∀ σ : Perm n, (v n t ∘ fun x => x ∘ σ) =ᵐ[law n P.prob] v n t) :
    Approx (law n P.prob) (v n t) (fun j => truncate v j n t) := by
  refine ⟨m,i,fun j => ⟨_,trunc_meas m j,rfl⟩,?_⟩
  filter_upwards [ae_all_iff.mpr s] with x hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |v n t x|)]
    with j hj
  exact indicator_of_mem (show x ∈ truncSet (v n t) j from ⟨hx,hj⟩) _

end KacLandau.Hierarchy.Exchange.Identify
end
