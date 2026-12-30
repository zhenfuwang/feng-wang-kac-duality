import KacLandau.JointFullDerivative

/-! # From exchangeability of a law to symmetry of its smooth density -/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace KacLandau.JointFisher.Angular.Full
open MaxwellMolecules Barrier.Entropy
variable {n : ℕ} {i j : Fin n} {a b c : Axis} {w f g : Config n → ℝ}


variable {P : PDF (Config n)} {γ T t : ℝ} {F : ℝ → PDF (Config n)}

theorem pair_even (c : Continuous P.val) (e : Exchangeable P.prob) (i j : Fin n) :
    EvenPair i j P.val := by
  by_cases r : i = j
  · subst j; intro x; simp [swap]
  let σ : Perm n := Equiv.swap i j
  let R := fun x : Config n => x ∘ σ
  have h : MeasurePreserving R volume volume := by
    rw [volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Velocity)) σ).symm
  have b : MeasurableEmbedding R :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Velocity) σ).symm.measurableEmbedding
  have m (x) : R (R x) = x := by funext; simp [R,σ]
  let Q : PDF (Config n) := ⟨P.val ∘ R,P.meas.comp h.measurable,fun x => P.nonneg _,
    h.integrable_comp_of_integrable P.int,(h.integral_comp b P.val).trans P.mass⟩
  have t : Q.prob = P.prob := by
    have v : MeasurePreserving id Q.prob P.prob := by
      apply mp_of_test measurable_id
      intro u
      refine Eq.trans ?_ (int_mp (e σ) u.meas)
      rw [Q.expect,P.expect]
      change (∫ x, P (R x) * u x) = ∫ x, P x * u (R x)
      refine Eq.trans ?_ (h.integral_comp b (fun x => P x * u (R x)))
      simp only [m]
    simpa using v.map_eq
  have a' : Continuous R := continuous_pi fun _ => continuous_apply _
  have y := Measure.eq_of_ae_eq (μ := volume) (PDF.same t) (c.comp a') c
  intro x
  rw [swap_eq r]
  exact congrFun y x

theorem exchange (q : IntegratedWeak (landauMaster γ n) T P F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (e : Exchangeable P.prob) (ht : t ∈ Icc 0 T) :
    Exchangeable (F t).prob := by
  rcases (ht.1.trans ht.2).eq_or_lt with k|k
  · rw [le_antisymm (ht.2.trans_eq k.symm) ht.1,q.initial]; exact e
  obtain ⟨M,m,b⟩ := q.cap k
  have v : ∀ᵐ x, P x ≤ M :=
    (b 0 (left_mem_Icc.mpr k.le)).mp ((PDF.same q.initial).mono fun _ a c => a ▸ c)
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap m v
  have h := master_consistent lo hi n
  have u := (unique_integrated_iff k (fun φ z l => (h φ z l).int')).mp (q.unique_master lo hi k)
  obtain ⟨_,d,_⟩ := h.identify a (collision_reversible γ n) (shells n)
    (fun x y => collision_conservative γ n _ (shell_radial n y) x) u ht
  exact (collision_equivariant γ n).limit e d

end KacLandau.JointFisher.Angular.Full
end
