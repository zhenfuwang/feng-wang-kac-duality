import KacLandau.HierarchyBridgeTable

/-!
# Deriving SignedTests from a finite spatial representation

For an active set S and two distinct exterior slots, build the signed
row in every time slice from the actual restricted cumulants. The
remaining finite hypothesis is the algebraic splitting of the generator
against those fields. Every convergence and time integrability assertion
in SignedTests is obtained below from compactness and the field bounds.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Scaling

variable {R n k : ℕ} {s T γ B A : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {Φ : Family} {p q : Fin R} {S : Labels R}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

def row (f : Curve) (G : Rows.Fields R) (p q : Fin R) (S : Labels R)
    (v : Levels) (t : ℝ) : Term → ℝ :=
  Rows.termsOf p q S (slice f G v t)

theorem integrated (hs : s ∈ Ioo 0 T) (b : bounded f T v)
    (g : Rows.Admissible f T G) (p q : Fin R) (S : Labels R) (i : Term) :
    Computes s T (fun t => row f G p q S v t i)
      (Rows.termsOf p q S (Rows.table f T (rampFields s T G) v) i) :=
  rows p q S (M := slice f G v) (entry hs b g) i

theorem ramp_convergence (hp : p ∉ S) (hq : q ∉ S) (d : p ≠ q) (hs : s ∈ Ioo 0 T)
    (w : TestsLimit f T Φ σ v) (b : bounded f T v)
    (cap : ∀ m N, Cap (Trace.period T) volume (lift f (Compactness.scaled f Φ m N)) A)
    (g : Rows.Admissible f T G) :
    ∃ L : Term → ℝ, (∀ i, Tendsto (fun j => rescale S.card (σ j)
      (Trace.ramp s T (row f G p q S (Rows.unscaled f Φ (σ j)))) i) atTop (𝓝 (L i))) ∧
      limiting S.card L = ∫ t in s..T, (t-s) * limiting S.card (row f G p q S v t) := by
  refine ⟨Rows.termsOf p q S (Rows.table f T (rampFields s T G) v),fun i => ?_,
    (limiting_eval S.card (U := row f G p q S v) (integrated hs b g p q S)).eval.symm⟩
  refine (Rows.term_limit hp hq d w (ramp_admissible hs g) i).congr fun j => ?_
  have e := (integrated hs (bounded_unscaled (Φ := Φ) (fun m => cap m (σ j))) g p q S i).eval
  simp only [rescale,Trace.ramp,e]

def unnormalize (k : ℕ) (B : ℝ) (u : ℝ → Term → ℝ) (t : ℝ) (i : Term) :=
  (2 * B^k)⁻¹ * u t i

def finiteRow (f : Curve) (G : Rows.Fields R) (p q : Fin R) (S : Labels R)
    (W : ∀ N, ℝ → Test (Config N)) (k : ℕ) (B : ℝ) (N : ℕ) :=
  unnormalize k B (row f G p q S (Rows.unscaled f (Trace.family k B W) N))

def source (f : Curve) (G : Rows.Fields R) (p q : Fin R) (S : Labels R)
    (v : Levels) (t : ℝ) :=
  limiting S.card (row f G p q S v t)

theorem source_time (g : Rows.Admissible f T G) (b : bounded f T v)
    (p q : Fin R) (S : Labels R) (h : 0 < T) :
    IntervalIntegrable (source f G p q S v) volume 0 T := by
  let M := slice f G v
  let D : Rows.Data R := fun k u => ∫ t in (0:ℝ)..T, (t-0)*M t k u
  have i (k u) : Computes 0 T (fun t => M t k u) (D k u) :=
    ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr (entry_int b g _ _),rfl⟩
  exact (limiting_eval S.card (U := row f G p q S v) (rows p q S i)).time

def RepresentsRows (γ T : ℝ) (f : Curve) (a : ScalarField)
    (G : Rows.Fields R) (p q : Fin R) (S : Labels R)
    (W : ∀ N, ℝ → Test (Config N)) (k : ℕ) (B : ℝ) (σ : ℕ → ℕ)
    (g : Factors S.card) (P : PDF Velocity) :=
  ∀ s ∈ Ioo 0 T, ∀ᶠ j in atTop, ∀ t ∈ Ioo s T,
    Contractions γ (extend g P (σ j)) (W (σ j)) f a (prefixSet S.card (σ j)) t
      (finiteRow f G p q S W k B (σ j) t)

/-- An exact bridge to the finite time tests, with no convergence
hypothesis beyond mixed-test convergence of the correlation functions. -/
theorem signed_tests (h : Regular f a) (bp : 0 < B) (hn : 0 < S.card)
    (hp : p ∉ S) (hq : q ∉ S) (d : p ≠ q)
    (growth : StrictMono σ) (w : TestsLimit f T (Trace.family k B W) σ v)
    (b : bounded f T v) (cap : ∀ m N, Cap (Trace.period T) volume
      (lift f (Compactness.scaled f (Trace.family k B W) m N)) A)
    (g : Factors S.card) (m : ∀ i, Profile (g i).val)
    (dom : ∀ s ∈ Ioo 0 T, ∃ C : ℝ, ∀ t ∈ Ioc s T, ∀ x, product g x ≤ C * (f t).tensor S.card x)
    (P : PDF Velocity) (j : Profile P.val) (ad : Rows.Admissible f T G)
    (repr : RepresentsRows γ T f a G p q S W k B σ g P) :
    Trace.SignedTests γ T f a σ atTop (fun i => W (σ i)) B k S.card
      (Trace.productPair v g) (source f G p q S v) := by
  refine ⟨fun i => extend g P (σ i),fun i => prefixSet S.card (σ i),
    fun i => finiteRow f G p q S W k B (σ i),?_,?_,repr,?_,?_,?_⟩
  · intro i l
    simp only [extend]
    split
    · exact m _
    exact j
  · filter_upwards [growth.tendsto_atTop.eventually (eventually_ge_atTop S.card)]
      with i hi using prefix_card hi
  · intro s hs
    refine .of_forall fun i l => ?_
    have u := bounded_unscaled (Φ := Trace.family k B W) (fun r => cap r (σ i))
    exact (integrated hs u ad p q S l).time.const_mul _
  · intro s hs
    obtain ⟨_,y⟩ := dom s hs
    exact prefix_limit h w growth hn P hs y
  intro s hs
  have ne : 2 * B^k ≠ 0 := by positivity
  simp only [finiteRow,unnormalize,← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  exact ramp_convergence hp hq d hs w b cap ad

end KacLandau.Hierarchy.Bridge
end
