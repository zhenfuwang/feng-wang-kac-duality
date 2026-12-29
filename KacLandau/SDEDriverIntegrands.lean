import KacLandau.SDEDriverOrdered

/-!
# Ordered particle and test integrands

For every configuration, contract the ordered array with the rows of
σ. This yields the original coefficient of §1.2, including the factor
√(2/N). Directional derivatives of the compact test then give the channel
integrand. We keep the pair directions as vectors, so that signs cannot
be lost when the stochastic integral is taken.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology RealInnerProductSpace
namespace KacLandau.SDE.Driver

open MaxwellMolecules MartingaleSystem
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {γ : ℝ} {X : ℝ≥0 → Ω → Config n} {m : ∀ t, StronglyMeasurable (X t)}
  {A : MartingaleSystem γ X m μ} {B : Set Ω} {s t : ℝ≥0}

def probe (c : Channel n) : Increments n :=
  fun i j r => if (i,j) = c.1.val ∧ r = c.2 then 1 else 0

def pairDirection (i j : Fin n) (r : Axis) : EuclideanSpace ℝ (Channel n) :=
  WithLp.toLp 2 (fun c => oriented (probe c) i j r)

theorem pairDirection_skew (i j : Fin n) (r : Axis) :
    pairDirection j i r = -pairDirection i j r := by
  ext c
  exact oriented_skew _ _ _ _

theorem pairDirection_upper {i j : Fin n} (u : i < j) (r : Axis) :
    pairDirection i j r = unitDir (channel u r) := by
  ext c
  rcases c with ⟨⟨⟨k,l⟩,e⟩,z⟩
  simp [pairDirection,oriented,u,probe,unitDir,channel,eq_comm]

def particleRow (γ : ℝ) (x : Config n) (i : Fin n) (a : Axis) :=
  √(2 / (n:ℝ)) • ∑ j, ∑ r, sigma γ (x i - x j) a r • pairDirection i j r

theorem particleRow_component (γ : ℝ) (x : Config n) (i : Fin n) (a : Axis)
    (c : Channel n) :
    particleRow γ x i a c = noise γ x c.1.val c.2 i a := by
  have k : particleRow γ x i a c = particleKick γ x (probe c) i a := by
    change EuclideanSpace.proj c (particleRow γ x i a) = _
    simp only [particleRow,particleKick,map_smul,map_sum,smul_eq_mul]
    rfl
  rw [k,particleKick_eq]
  refine Eq.trans (sum_eq_single_of_mem c.1.val c.1.property ?_) ?_
  · intro e _ h
    exact sum_eq_zero fun r _ => by simp [probe,h]
  · simp [probe]

def testRow (γ : ℝ) (f : Config n → ℝ) (x : Config n) :=
  ∑ i, ∑ a, (fderiv ℝ f x (unit (i,a))) • particleRow γ x i a

theorem testRow_eq (γ : ℝ) (f : Config n → ℝ) (x : Config n) :
    testRow γ f x = row γ f x := by
  ext c
  change EuclideanSpace.proj c (testRow γ f x) = fderiv ℝ f x (noise γ x c.1.val c.2)
  conv_rhs => rw [← expansion (noise γ x c.1.val c.2)]
  simp only [testRow,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type,coord_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  exact congrArg (· * _) (particleRow_component γ x i a c)

theorem particleRow_cut (γ : ℝ) (i : Fin n) (a : Axis) (x : Config n) (k : ℕ) :
    row γ (shellCut k * (coord (i,a) : Config n → ℝ)) x = shellCut k x • particleRow γ x i a := by
  ext c
  change integrand γ (shellCut k * (coord (i,a) : Config n → ℝ)) c x =
    shellCut k x * particleRow γ x i a c
  rw [integrand_cut γ k (coord (i,a)).contDiff,integrand,ContinuousLinearMap.fderiv,
    coord_apply,particleRow_component]

namespace WienerIntegral
variable (L : WienerIntegral n μ) (I : IntegralDecomposition A)

/-- Integrating the single signed direction on an elementary predictable
rectangle gives precisely the increment of the corresponding ordered pair. -/
theorem pair_increment (i j : Fin n) (a : Axis) (l : s ≤ t) (b : MeasurableSet[Past X m s] B) :
    ∃ v : NoiseSpace n μ,
      ((v : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
        (Ioc (s:ℝ) t ×ˢ B).indicator (fun _ => pairDirection i j a)) ∧
      ((L.completed I v : Source n Ω → ℝ) =ᵐ[source n μ]
        (Prod.fst ⁻¹' B).indicator (fun z => L.ordered I i j a t z - L.ordered I i j a s z)) := by
  have w {i j : Fin n} (h : i < j) :
      ∃ v : NoiseSpace n μ,
        ((v : ℝ × Ω → _) =ᵐ[((volume : Measure ℝ).prod μ)]
          (Ioc (s:ℝ) t ×ˢ B).indicator (fun _ => pairDirection i j a)) ∧
        ((L.completed I v : Source n Ω → ℝ) =ᵐ[source n μ]
          (Prod.fst ⁻¹' B).indicator (fun z => L.ordered I i j a t z - L.ordered I i j a s z)) := by
    let c := channel h a
    let u := (Past X m).le s _ b
    refine ⟨bar c s t u,?_,?_⟩
    · rw [← after_bar c l]
      let d := rectPulse c t (MeasurableSet.univ (α := Ω))
      unfold after
      filter_upwards [cut_ae _ (d.H μ),(d.vector_mem μ).coeFn_toLp] with z e f
      rw [e,Pulse.H,pairDirection_upper h]
      by_cases q : z ∈ Ioi (s:ℝ) ×ˢ B
      · rw [indicator_of_mem q,f]
        have y : (s:ℝ) < z.1 := q.1
        have p : 0 < z.1 := s.coe_nonneg.trans_lt y
        by_cases k : z.1 ≤ t <;> simp [Pulse.vector,Pulse.cell,d,rectPulse,c,y,p,k,q.2]
      · rw [indicator_of_notMem q,indicator_of_notMem (fun x => q ⟨x.1.1,x.2⟩)]
    · rw [L.interval_locality I c l b]
      filter_upwards [cut_ae (measurable_fst u) (L.candidate I c t - L.candidate I c s),
        Lp.coeFn_sub (L.candidate I c t) (L.candidate I c s)] with z e f
      rw [e]
      by_cases y : z ∈ Prod.fst ⁻¹' B
      · rw [indicator_of_mem y,indicator_of_mem y,f,Pi.sub_apply,
          L.ordered_upper I h,L.ordered_upper I h]
      · rw [indicator_of_notMem y,indicator_of_notMem y]
  rcases lt_trichotomy i j with h|h|h
  · exact w h
  · subst j
    refine ⟨0,?_,?_⟩
    · have e : pairDirection i i a = 0 := by ext; simp [pairDirection,oriented]
      rw [e]
      refine (Lp.coeFn_zero _ _ _).trans ?_
      exact ae_of_all _ fun z => by simp
    · rw [map_zero]
      refine (Lp.coeFn_zero _ _ _).trans ?_
      exact ae_of_all _ fun z => by simp [ordered,oriented]
  obtain ⟨v,p,q⟩ := w h
  refine ⟨-v,?_,?_⟩
  · filter_upwards [p,Lp.coeFn_neg v] with z e f
    rw [f,Pi.neg_apply,e,pairDirection_skew j i]
    by_cases y : z ∈ Ioc (s:ℝ) t ×ˢ B <;> simp [y]
  · rw [map_neg]
    filter_upwards [q,Lp.coeFn_neg (L.completed I v)] with z e f
    rw [f,Pi.neg_apply,e]
    by_cases y : z ∈ Prod.fst ⁻¹' B
    · rw [indicator_of_mem y,indicator_of_mem y,L.ordered_skew I j i,L.ordered_skew I j i]
      ring
    · rw [indicator_of_notMem y,indicator_of_notMem y,neg_zero]

end WienerIntegral
end KacLandau.SDE.Driver
end
