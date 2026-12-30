import KacLandau.ParabolicWalk

/-! # Preservation of exchangeability by the regularized scheme -/

noncomputable section
open MeasureTheory
namespace KacLandau.Barrier.ViscousWalk

variable {n : ℕ} {χ : ℝ → ℝ} {γ ε M : ℝ} {P : PDF (Config n)}

theorem reindex_shift (σ : Perm n) (x : Config n) (r : ℝ) (i : Fin n) (a : Axis) :
    reindex σ x + r • axis (i,a) = reindex σ (x + r • axis (σ i,a)) := by
  funext j
  simp [reindex,axis,Pi.single_apply,σ.injective.eq_iff]

theorem equivariant (γ : ℝ) (p : 0 < ε) (cut : Profile χ) (n : ℕ) :
    (walk_profile γ p cut n).Equivariant := by
  intro σ m w
  apply Test.ext
  intro x
  change (choices γ p cut m n).apply (w.comp (reindex_meas σ)).val x =
    (choices γ p cut m n).apply w.val (reindex σ x)
  unfold Mix.apply
  refine congrArg (_ + ·) ?_
  symm
  apply Fintype.sum_equiv ((σ.prodCongr (σ.prodCongr (Equiv.refl _))).sumCongr
    (σ.prodCongr (Equiv.refl _)))
  rintro (k|⟨i,a⟩)
  · simp only [choices,Equiv.sumCongr_apply,Sum.map_inl,Sum.elim_inl,rotation,Jump.delta,
      rate,hit,reindex_collide,Test.comp_apply]
    rfl
  simp only [choices,Equiv.sumCongr_apply,Sum.map_inr,Sum.elim_inr,thermal,Jump.delta,
    reindex_shift,Test.comp_apply]
  rfl

end KacLandau.Barrier.ViscousWalk
end
