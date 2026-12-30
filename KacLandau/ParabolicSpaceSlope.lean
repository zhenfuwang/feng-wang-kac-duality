import KacLandau.ParabolicSpaceRemainder

/-! # Controlling initial derivatives by short secants -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

theorem secant {t A C b σ : ℝ} (pt : 0 < t) (k : ℕ) (a : 0 ≤ A) (_c : 0 ≤ C)
    {f g v w d : ℝ → ℝ}
    (j : ∀ s ∈ Icc 0 (t^(k+1)), HasDerivAt f (v s) s ∧ HasDerivAt v (w s) s ∧
      HasDerivAt g (d s) s ∧ |w s| ≤ A / t^k ∧ |f s - g s| ≤ C * t^(k+2) ∧
      |d s - b| ≤ σ) :
    |v 0 - b| ≤ A*t + 2*C*t + σ := by
  let r := t^(k+1)
  have p : 0 < r := by unfold r; positivity
  have h : ContinuousOn (fun s => f s - g s) (Icc 0 r) :=
    fun s hs => ((j s hs).1.sub (j s hs).2.2.1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,y⟩ := exists_hasDerivAt_eq_slope _ (fun s => v s - d s) p h fun t ht =>
    ((j t (Ioo_subset_Icc_self ht)).1.sub (j t (Ioo_subset_Icc_self ht)).2.2.1)
  have l : |v s - d s| ≤ 2*C*t := by
    rw [y,sub_zero,abs_div,abs_of_pos p,div_le_iff₀ p]
    refine (abs_sub _ _).trans ((add_le_add (j r ⟨p.le,le_rfl⟩).2.2.2.2.1
      (j 0 ⟨le_rfl,p.le⟩).2.2.2.2.1).trans_eq ?_)
    unfold r
    ring
  have m : |v 0 - v s| ≤ A*t := by
    have z (u) (hu : u ∈ Icc 0 s) := (j u (Icc_subset_Icc_right hs.2.le hu)).2.1
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope v w hs.1
      (fun u h => (z u h).continuousAt.continuousWithinAt)
      (fun u h => z u (Ioo_subset_Icc_self h))
    rw [sub_zero,eq_div_iff hs.1.ne'] at e
    rw [abs_sub_comm,← e,abs_mul,abs_of_pos hs.1]
    refine (mul_le_mul (j u ⟨hu.1.le,hu.2.le.trans hs.2.le⟩).2.2.2.1
      hs.2.le hs.1.le (div_nonneg a (by positivity))).trans_eq ?_
    unfold r
    rw [pow_succ,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have q := (j s (Ioo_subset_Icc_self hs)).2.2.2.2.2
  exact (abs_sub_le _ (d s) _).trans (add_le_add
    ((abs_sub_le _ (v s) _).trans (add_le_add m l)) q)

theorem eventually_short {ι : Type} {l : Filter ι} {t : ι → ℝ}
    (h : Tendsto t l (𝓝 0)) {Q : ι → ℝ → Prop}
    (e : ∀ᶠ z in l ×ˢ 𝓝 (0:ℝ), Q z.1 z.2) :
    ∀ᶠ i in l, ∀ r ∈ Icc 0 (t i), Q i r := by
  obtain ⟨f,hf,g,hg,b⟩ := eventually_prod_iff.mp e
  obtain ⟨δ,p,w⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [hf,h.eventually (gt_mem_nhds p)] with i hi ht
  intro r hr
  refine b hi (w ?_)
  rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hr.1]
  exact hr.2.trans_lt ht

theorem secant_limit {ι : Type} {l : Filter ι} {t : ι → ℝ} {A C b : ℝ}
    (pt : ∀ᶠ i in l, 0 < t i) (ht : Tendsto t l (𝓝 0))
    (k : ℕ) (a : 0 ≤ A) (c : 0 ≤ C)
    {f g v w d : ι → ℝ → ℝ}
    (j : ∀ᶠ i in l, ∀ s ∈ Icc 0 ((t i)^(k+1)), HasDerivAt (f i) (v i s) s ∧
      HasDerivAt (v i) (w i s) s ∧ HasDerivAt (g i) (d i s) s ∧
      |w i s| ≤ A / (t i)^k ∧ |f i s - g i s| ≤ C * (t i)^(k+2))
    (hd : Tendsto (Function.uncurry d) (l ×ˢ 𝓝 (0:ℝ)) (𝓝 b)) :
    Tendsto (fun i => v i 0) l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have r := ht.pow (k+1)
  rw [zero_pow (Nat.succ_ne_zero _)] at r
  have e : ∀ᶠ i in l, ∀ s ∈ Icc 0 ((t i)^(k+1)), |d i s - b| ≤ ε/2 := by
    apply eventually_short r
    filter_upwards [hd.eventually (Metric.ball_mem_nhds _ (half_pos he))] with z hz
    rw [Real.dist_eq] at hz
    exact hz.le
  have v0 := (ht.const_mul A).add (ht.const_mul (2*C))
  simp only [mul_zero,add_zero] at v0
  filter_upwards [pt,e,j,v0.eventually (gt_mem_nhds (half_pos he))] with i p q y r
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (secant p k a c (f := f i) (g := g i) (v := v i)
    (w := w i) (d := d i) (σ := ε/2) (fun s hs => ?_)) ?_
  · exact ⟨(y s hs).1,(y s hs).2.1,(y s hs).2.2.1,(y s hs).2.2.2.1,
      (y s hs).2.2.2.2,q s hs⟩
  exact (add_lt_add_left r (ε/2)).trans_eq (add_halves ε)

end KacLandau.Parabolic.Interior
end
