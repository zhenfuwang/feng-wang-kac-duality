import KacLandau.EntropyRootApprox

/-! # A common integrable majorant along a subsequence of mollifications -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {g q : Config n → ℝ}

theorem envelope (i : Integrable g) {m : ℕ → ℕ}
    (a : ∀ j, lOne (mollify (m j) g - g) ≤ (1/2)^j) :
    ∃ D : Config n → ℝ, Integrable D ∧
      ∀ᵐ x, (∀ j, |mollify (m j) g x| ≤ D x) ∧
        Tendsto (fun j => mollify (m j) g x) atTop (𝓝 (g x)) := by
  let f (j : ℕ) (x : Config n) := |mollify (m j) g x - g x|
  have bnd (j) : Integrable (f j) := ((int (m j) i).sub i).abs
  have nn (j x) : 0 ≤ f j x := abs_nonneg _
  let E (x : Config n) := ∑' j, ENNReal.ofReal (f j x)
  have u (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f j x)) volume :=
    (bnd j).aemeasurable.ennreal_ofReal
  have me : AEMeasurable E volume := AEMeasurable.tsum u
  have b : (∫⁻ x, E x) ≤ ENNReal.ofReal (∑' j : ℕ, (1/2:ℝ)^j) := by
    unfold E
    rw [lintegral_tsum u,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (bnd j) (ae_of_all _ (nn j))]
    exact ENNReal.ofReal_le_ofReal (a j)
  have h := (b.trans_lt ENNReal.ofReal_lt_top).ne
  have d := integrable_toReal_of_lintegral_ne_top me h
  refine ⟨_,i.abs.add d,?_⟩
  filter_upwards [ae_lt_top' me h] with x hx
  have k : Summable (fun j => f j x) := by
    simpa only [ENNReal.toReal_ofReal (nn _ _)] using
      (ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (f j x)) hx.ne)
  refine ⟨fun j => ?_,?_⟩
  · have y : f j x ≤ (E x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp (ENNReal.le_tsum j)
    change |mollify (m j) g x| ≤ |g x| + (E x).toReal
    exact (sub_le_iff_le_add').mp ((abs_sub_abs_le_abs_sub _ _).trans y)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,f] using k.tendsto_atTop_zero

theorem common (i : Integrable g) (j : Integrable q) :
    ∃ (m : ℕ → ℕ) (D E : Config n → ℝ), Integrable D ∧ Integrable E ∧
      (∀ᵐ x, (∀ r, |mollify (m r) g x| ≤ D x) ∧
        Tendsto (fun r => mollify (m r) g x) atTop (𝓝 (g x))) ∧
      (∀ᵐ x, (∀ r, |mollify (m r) q x| ≤ E x) ∧
        Tendsto (fun r => mollify (m r) q x) atTop (𝓝 (q x))) := by
  have a (r : ℕ) : ∃ k, lOne (mollify k g - g) ≤ (1/2)^r ∧
      lOne (mollify k q - q) ≤ (1/2)^r := by
    have p : 0 < (1/2:ℝ)^r := by positivity
    obtain ⟨k,u,v⟩ := (((strong i).eventually (gt_mem_nhds p)).and
      ((strong j).eventually (gt_mem_nhds p))).exists
    exact ⟨k,u.le,v.le⟩
  choose m u v using a
  obtain ⟨D,d,b⟩ := envelope i u
  obtain ⟨E,e,c⟩ := envelope j v
  exact ⟨m,D,E,d,e,b,c⟩

end KacLandau.Barrier.Entropy.Root
end
