import KacLandau.HierarchyChargeRate

/-! # Bounded zeroth order terms for a localized nonlinear test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}

variable {b : Velocity → ℝ}

/-- Move the first input velocity to slot i, preserving the order of all other slots. -/
def place (i : Fin (n+1)) (x : Config (n+1)) : Config (n+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) 0 x)

theorem place_mp (P : PDF Velocity) (i : Fin (n+1)) :
    MeasurePreserving (place i) (law (n+1) P.prob) (law (n+1) P.prob) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P.prob) i).symm.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P.prob) 0)

theorem place_insert (i : Fin (n+1)) (x : Config n) (v : Velocity) :
    place i (prependVelocity v x) = i.insertNth v x := by
  rw [place,prependVelocity,MeasurableEquiv.apply_symm_apply]
  rfl

def lastTwo (n : ℕ) := (place (Fin.last (n+1))) ∘ (place (Fin.last (n+1)))

theorem lastTwo_mp (P : PDF Velocity) (n : ℕ) :
    MeasurePreserving (lastTwo n) (law (n+2) P.prob) (law (n+2) P.prob) :=
  (place_mp P _).comp (place_mp P _)

def single (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ)
    (u w : Config (n+1) → ℝ) :=
  bilinear γ P u w + samePair P.prob (first P b) u w -
    samePair P.prob (directedRatio γ P) u w

def source (γ : ℝ) (P : PDF Velocity) (b : Velocity → ℝ)
    (u w : Config (n+1) → ℝ) (d : Config (n+1+2) → ℝ) :=
  (∑ i, single γ P b (u ∘ place (Fin.last n)) (w ∘ place i)) +
  √((((n+1 : ℕ) : ℝ)+1)*(((n+1 : ℕ) : ℝ)+2)) *
    higherLevel P.prob (directedKernel γ P b) w (d ∘ lastTwo (n+1))

theorem same_bound {V : Velocity × Velocity → ℝ} (k : MemLp V 2 (P.prob.prod P.prob))
    (i : MemLp u 2 (law (n+1) P.prob)) (j : MemLp w 2 (law (n+1) P.prob))
    (l : normSq P.prob w ≤ normSq P.prob u) :
    |samePair P.prob V u w| ≤ rate P.prob V * normSq P.prob u := by
  refine (same_pair_bound k i j).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l) (Real.sqrt_nonneg _)).trans_eq ?_)
    (Real.sqrt_nonneg _))
  exact Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem single_lower (s : Good γ M L P b) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (j : MemLp w 2 (law (n+1) P.prob)) (l : normSq P.prob w ≤ normSq P.prob u) :
    -single γ P b u w ≤ control γ M L P b * normSq P.prob u := by
  have a : 0 ≤ normSq P.prob u := integral_nonneg fun _ => sq_nonneg _
  have y : 0 ≤ rate P.prob (directedKernel γ P b) := Real.sqrt_nonneg _
  unfold single control
  linarith only [(neg_le_abs _).trans (bilinear_bound s.density m i j l),
    (neg_le_abs _).trans (same_bound s.one i j l),(le_abs_self _).trans (same_bound s.two i j l),
    mul_nonneg y a]

theorem source_lower (s : Good γ M L P b) (m : Measurable u) (i : MemLp u 2 (law (n+1) P.prob))
    (j : MemLp w 2 (law (n+1) P.prob)) (l : normSq P.prob w ≤ normSq P.prob u)
    (r : MemLp d 2 (law (n+1+2) P.prob)) :
    -(control γ M L P b * ((3*(((n+1 : ℕ) : ℝ))+2) * normSq P.prob u +
      (((n+1 : ℕ) : ℝ)+2) * normSq P.prob d)) ≤ 2 * source γ P b u w d := by
  let N := ((n+1 : ℕ) : ℝ)
  let D := control γ M L P b
  have z : 0 ≤ N := Nat.cast_nonneg _
  have a : 0 ≤ normSq P.prob u := integral_nonneg fun _ => sq_nonneg _
  have c : 0 ≤ normSq P.prob d := integral_nonneg fun _ => sq_nonneg _
  have p := price_nn s.density
  have t : rate P.prob (directedKernel γ P b) ≤ D := by
    unfold D control rate
    exact le_add_of_nonneg_left (by positivity)
  have y : 0 ≤ rate P.prob (directedKernel γ P b) := Real.sqrt_nonneg _
  have x := y.trans t
  have est (k : Fin (n+1)) :
      -single γ P b (u ∘ place (Fin.last n)) (w ∘ place k) ≤ D * normSq P.prob u := by
    have u' : normSq P.prob (u ∘ place (Fin.last n)) = normSq P.prob u :=
      mp_int (place_mp P _) i.integrable_sq
    have w' : normSq P.prob (w ∘ place k) = normSq P.prob w :=
      mp_int (place_mp P _) j.integrable_sq
    exact (single_lower s (m.comp (place_mp P _).measurable)
      (i.comp_measurePreserving (place_mp P _)) (j.comp_measurePreserving (place_mp P _))
      (w'.le.trans (l.trans u'.ge))).trans_eq (congrArg (D * ·) u')
  have m' := Finset.sum_le_sum (s := Finset.univ) (fun k _ => est k)
  rw [Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at m'
  have rd := higherLevel_bound s.interaction j (r.comp_measurePreserving (lastTwo_mp P (n+1)))
  rw [show normSq P.prob (d ∘ lastTwo (n+1)) = normSq P.prob d from
    mp_int (lastTwo_mp P _) r.integrable_sq] at rd
  have e : √((N+1)*(N+2)) ≤ N+2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have k : √(normSq P.prob w * normSq P.prob d) ≤ (normSq P.prob u + normSq P.prob d) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      nlinarith [sq_nonneg (normSq P.prob u - normSq P.prob d),mul_le_mul_of_nonneg_right l c]⟩
  have g := ((neg_le_abs _).trans rd).trans
    (mul_le_mul t k (Real.sqrt_nonneg _) x)
  have q := (mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg ((N+1)*(N+2)))).trans
    (mul_le_mul_of_nonneg_right e (by positivity))
  unfold source
  linarith only [m',q]

end KacLandau.Hierarchy.Exchange
end
