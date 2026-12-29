import KacLandau.Regular
import KacLandau.Consequences

/-! # Reduction to a space-time estimate for two velocities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau

abbrev Ensemble := ∀ n : ℕ, ℝ → PDF (Config n)

/-- The finite-particle Cauchy problems, one for each positive particle number. -/
def MasterFamily (γ T : ℝ) (P : PDF Velocity) (F : Ensemble) :=
  ∀ n : ℕ, 0 < n → UniqueWeak (landauMaster γ n) T (P.tensor n) (F n)

theorem prob_zero (P Q : PDF (Config 0)) : P.prob = Q.prob := by
  refine Measure.ext fun s _ => ?_
  rcases eq_empty_or_nonempty s with h|⟨x,h⟩
  · simp [h]
  have e : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ h
  simp [e]

variable {γ T t : ℝ} {f : Curve} {a : ScalarField} {F : Ensemble}

theorem unique_zero (P : PDF Velocity) (G : ℝ → PDF (Config 0)) :
    UniqueWeak (landauMaster γ 0) T (P.tensor 0) G := by
  refine ⟨⟨prob_zero _ _,⟨1,fun s _ => ?_⟩,?_⟩,fun _ _ _ _ => prob_zero _ _⟩
  · exact (PDF.same (prob_zero (G s) (P.tensor 0))).mono fun x hx => by simp [hx]
  intro φ _ _
  have e : (fun s => ∫ x, φ x ∂(G s).prob) = fun _ : ℝ => ∫ x, φ x ∂(G 0).prob :=
    funext fun s => by rw [prob_zero (G s) (G 0)]
  have z : landauMaster γ 0 φ = fun _ => 0 := funext fun _ => by simp [landauMaster]
  rw [e,z]
  refine ⟨continuousOn_const,fun s _ => ⟨integrable_const _,?_⟩⟩
  rw [integral_zero]
  exact hasDerivAt_const _ _

theorem MasterFamily.all {P : PDF Velocity} (h : MasterFamily γ T P F) (n : ℕ) :
    UniqueWeak (landauMaster γ n) T (P.tensor n) (F n) := by
  cases n with
  | zero => exact unique_zero _ _
  | succ n => exact h _ (Nat.succ_pos n)

/-- The collision equation and the square-integrability estimate suffice.
The support condition records the cancellation at zeros of f. -/
structure PairEstimate (γ T : ℝ) (f : Curve) (a : ScalarField) : Prop where
  marginal : ∀ t, 0 < t → ∀ v, ∫ w, raw γ (f t).val v w = a t v
  support : ∀ᵐ t, t ∈ Ioo 0 T → SupportedPair γ (f t)
  space : ∀ᵐ t, t ∈ Ioo 0 T → Integrable (costPair γ (f t))
  time : IntegrableOn (fun t => cost γ (f t)) (Ioo 0 T)

theorem PairEstimate.reduce (h : PairEstimate γ T f a)
    (l : -3 ≤ γ) (r : γ ≤ 1) (d : Regular f a)
    (e : ∀ t ∈ Icc 0 T, NormalEnergy (f t))
    (sys : MasterFamily γ T (f 0) F) (ht : t ∈ Icc 0 T) :
    Contiguous (fun n => (F n t).prob) (f t).prob ∧ Chaos (fun n => F n t) (f t) := by
  obtain ⟨M,hM,b⟩ := d.cap
  have p (n) := master_limit l r (sys.all n) (e 0 ⟨le_rfl,ht.1.trans ht.2⟩)
    hM (b 0 le_rfl) ht
  have sub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have g : Contiguous (fun n => (F n t).prob) (f t).prob := by
    refine contiguous_of_dual (μ := fun s => (f s).prob)
      (V := fun s => collisionKernel γ (f s) (a s))
      (u := fun s => score (f s) (a s)) (B := fun s => 1 + 49 * cost γ (f s)) ht.1 ?_ ?_ ?_
    · have w : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 t) :=
        integrableOn_const measure_Ioo_lt_top.ne
      exact Integrable.add w (Integrable.const_mul (h.time.mono_set sub) _)
    · filter_upwards [h.support,h.space] with s ds is hs
      exact collision_control (h.marginal s hs.1) (d.zero_mass hs.1)
        (ae_of_all _ (d.supp hs.1)) (ds (sub hs)) ((d.profile hs.1).meas γ) (is (sub hs))
    · intro n w
      refine ⟨_,(d.flow (T := t) l r n).trace (master_consistent l r n).dense ?_ w
        ((p n).dual w)⟩
      filter_upwards [h.support] with s ds hs
      exact tensor_defect γ (f s) (a s) (d.profile hs.1) (ae_of_all _ (d.supp hs.1))
        (ds (sub hs)) n
  exact ⟨g,chaos_of_contiguous g (e _ ht) (fun n => (p n).norm) (fun n => (p n).symm)
    hM (b _ ht.1) (fun n => (p n).cap)⟩

end KacLandau
end
