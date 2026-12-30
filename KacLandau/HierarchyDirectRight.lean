import KacLandau.HierarchyDirectAdjusted

/-! # Right-hand time averages for a signed interaction term -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Physical
open Bridge Compactness Bridge.Moll Barrier

variable {n : ℕ} {γ T M L A r : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
namespace Direct
open Finset
variable {P : PDF Velocity} {b : Velocity → ℝ} {u : Velocity → ℝ}
variable {φ ψ : Config (n+1) → ℝ} {i : Fin (n+1)}
variable {δ : ℝ} {k : ℕ}
variable {D : Index (n+1) → Config (n+1) → ℝ}
variable {s B t : ℝ} {E : Index (n+1) → ℝ × Config (n+1) → ℝ}
open PhysicalProbe
variable {X K : ℝ → ℝ}

theorem ramp_int (j : IntegrableOn K (Ioc 0 T)) (sb : s < B) :
    IntegrableOn (fun t => ramp s B t * (-K t)) (Ioc 0 T) := by
  refine j.integrable.neg.bdd_mul (ramp_lip s B).continuous.aestronglyMeasurable
    (c := B-s) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (ramp_bounds sb t).1]
  exact (ramp_bounds sb t).2

theorem target_int (i : IntegrableOn X (Ioc 0 T)) (j : IntegrableOn K (Ioc 0 T))
    (sb : s < B) : IntegrableOn (target X K s B) (Ioc 0 T) := by
  have q := i.integrable.indicator (measurableSet_Ioc (a := s) (b := B))
  refine ((ramp_int j sb).integrable.sub q).congr (ae_of_all _ fun t => ?_)
  simp only [Pi.sub_apply,target,window,indicator]
  split <;> simp

theorem average (i : IntegrableOn X (Ioc 0 T)) (j : IntegrableOn K (Ioc 0 T))
    (hs : 0 < s) (sb : s < B) (bt : B ≤ T)
    (h : 0 ≤ ∫ t in Ioc (0:ℝ) T, target X K s B t) :
    (∫ t in Ioc s B, X t) ≤ ∫ t in Ioc (0:ℝ) T, ramp s B t * (-K t) := by
  have q := i.integrable.indicator (measurableSet_Ioc (a := s) (b := B))
  have e : target X K s B = (fun t => ramp s B t * (-K t)) - (Ioc s B).indicator X := by
    funext t
    simp only [Pi.sub_apply,target,window,indicator]
    split <;> simp
  simp only [e,Pi.sub_apply] at h
  rwa [integral_sub (ramp_int j sb).integrable q,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hs.le bt),sub_nonneg] at h

theorem ramp_limit (j : IntegrableOn K (Ioc 0 T)) (hs : 0 < s) :
    Tendsto (fun k => (∫ t in Ioc (0:ℝ) T, ramp s (s+radius k) t * (-K t)) / radius k)
      atTop (𝓝 (-(∫ t in Ioc s T, K t))) := by
  let F (k : ℕ) (t : ℝ) := ramp s (s+radius k) t * (-K t) / radius k
  have p (k) := lt_add_of_pos_right s (radius_pos k)
  have r := tendsto_integral_of_dominated_convergence (F := F)
    (f := (Ioc s T).indicator (-K)) _ (fun k =>
      ((ramp_int j (p k)).integrable.div_const (radius k)).aestronglyMeasurable)
    j.integrable.norm (fun k => ae_of_all _ fun t => by
      obtain ⟨a,b⟩ := ramp_bounds (p k) t
      rw [add_sub_cancel_left] at b
      unfold F
      rw [norm_div,norm_mul,norm_neg,Real.norm_of_nonneg a,
        Real.norm_of_nonneg (radius_pos _).le,div_le_iff₀ (radius_pos _),mul_comm ‖K t‖]
      exact mul_le_mul_of_nonneg_right b (norm_nonneg _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      apply tendsto_const_nhds.congr'
      rcases lt_or_ge s t with l|l
      · filter_upwards [radius_lim.eventually (gt_mem_nhds (sub_pos.mpr l))] with k hk
        simp only [F,indicator_of_mem (show t ∈ Ioc s T from ⟨l,ht.2⟩),Pi.neg_apply,
          ramp,add_sub_cancel_left,min_eq_left (hk.le.trans (le_max_right _ _))]
        rw [mul_div_cancel_left₀ _ (radius_pos k).ne']
      filter_upwards with k
      simp [F,ramp_zero (p k) l,indicator_of_notMem
        (show t ∉ Ioc s T from fun y => l.not_gt y.1)])
  rw [integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hs.le le_rfl)] at r
  simp only [Pi.neg_apply,integral_neg] at r
  exact r.congr fun _ => by unfold F; rw [integral_div]

end Direct

end KacLandau.Hierarchy.Exchange.Physical
end
