import KacLandau.WeakTrace
import KacLandau.TraceDistance
import KacLandau.TraceFlux
import KacLandau.TraceCalculus

/-!
# Strong attainment of the initial datum

The only trace input is distributional convergence. The proof uses the density
bound, energy normalization, and a high initial moment. It precedes all use
of Fisher information. This avoids requiring convergence of any spatial
derivative or a positive lower bound on the initial density.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.SmoothSolution

open TraceEnergy
variable {γ M N t : ℝ} {f : Curve} {a : ScalarField}
  (h : SmoothSolution γ M f a) (m : MomentBound γ 1 f N)
include h

theorem moments (i : HighMoment γ (f 0)) : ∃ N, MomentBound γ 1 f N := by
  have p : CutControl γ M f := ⟨h.upper,h.one,h.normal,fun c _ ht => h.cut_bound c ht⟩
  exact p.moments i.int 1

theorem R_deriv (p : 0 < t) :
    HasDerivAt (fun s => R (f s)) (2 * ∫ v, f t v * a t v) t := by
  rw [← integral_const_mul]
  refine (h.rapid_f.mul h.rapid_f).integral_deriv
    (((h.rapid_f.mul h.rapid_a).mul_growth (growth_const (2:ℝ))).major
      (g := fun s v => 2 * (f s v * a s v))
      (fun s hs => continuous_const.mul ((h.rapid_f.space s hs).mul (h.rapid_a.space s hs)))
      (fun s hs x => continuousAt_const.mul ((h.rapid_f.time s hs x).mul (h.rapid_a.time s hs x)))
      (fun s _ x => by rw [mul_comm (2:ℝ)])) ?_ p
  intro s hs v
  exact ((h.point s hs v).mul (h.point s hs v)).congr_deriv (by ring)

theorem J_deriv {s : ℝ} (p : 0 < t) (q : 0 < s) :
    HasDerivAt (fun r => J (f r) (f t)) (∫ v, a s v * probe (f t) v) s := by
  have b := (probe_rapid (h.spatial p).toProfile).growth
  simp_rw [J,PDF.expect]
  exact (h.rapid_f.mul_growth b).integral_deriv (h.rapid_a.mul_growth b)
    (fun r hr v => (h.point r hr v).mul_const _) q

theorem cross_zero :
    Tendsto (fun s => 2 * ((∫ v, f 0 v ∂(f s).prob) - R (f 0))) (𝓝[>] 0) (𝓝 0) := by
  have e : (∫ v, f 0 v ∂(f 0).prob) = R (f 0) := (f 0).expect _
  simpa only [e,sub_self,mul_zero] using ((h.test (f 0).int).sub_const (R (f 0))).const_mul 2

include m

theorem slice (p : t ∈ Ioc (0:ℝ) 1) : Slice γ M N (f t) :=
  ⟨h.lower,h.upper,h.one,m.one,h.cap_all _ p.1.le,m.int t ⟨p.1.le,p.2⟩,
    m.bound t ⟨p.1.le,p.2⟩⟩

theorem energy : EnergyRate (fun s => R (f s)) (fun s => TraceEnergy.D γ (f s))
    M (loss γ M N * N) (coercivity γ M) := by
  refine ⟨coercivity_pos _ h.one,mul_nonneg (loss_nn _ h.one _) (zero_le_one.trans m.one),
    fun _ _ => R_nn _,fun _ ht => R_le (h.cap_all _ ht.1.le),fun _ _ => D_nn _ _,
    fun _ ht => (h.R_deriv ht.1).differentiableAt,fun s hs => ?_⟩
  rw [(h.R_deriv hs.1).deriv]
  exact R_rate (h.slice m hs) (h.spatial hs.1) (h.normal _ hs.1.le) (h.rapid_a.at_time hs.1)
    (h.equation s hs.1)

theorem W_small : TraceEnergy.Small (fun s => W (f s) (f 0)) := by
  have b := (h.energy m).probe_small (gain_nn h.one N)
    (J := fun t s => J (f s) (f t))
    (fun _ ht _ hs => (h.J_deriv ht.1 hs.1).differentiableAt)
    (fun t ht s hs η e => by
      rw [(h.J_deriv ht.1 hs.1).deriv]
      exact J_rate (h.slice m hs) (h.spatial hs.1) (h.slice m ht) (h.spatial ht.1).toProfile
        (h.rapid_a.at_time hs.1) (h.equation s hs.1) e)
    (fun t _ => h.test (probe_int (f t)))
  have w := (h.test (probe_int (f 0))).const_sub (J (f 0) (f 0))
  change Tendsto (fun s => J (f 0) (f 0) - J (f s) (f 0)) _ (𝓝 (J (f 0) (f 0) - J (f 0) (f 0))) at w
  rw [sub_self] at w
  refine (b.add_vanish w).transfer fun ε he => ⟨1,one_pos,?_⟩
  filter_upwards [near] with s hs
  rw [W_eq (h.cap_all _ hs.1.le) h.initial_cap,one_mul]
  exact le_add_of_nonneg_left he.le

theorem lOne_small : TraceEnergy.Small (fun s => lOne ((f s).val - (f 0).val)) := by
  apply (h.W_small m).transfer
  intro ε he
  obtain ⟨δ,d,b⟩ := exists_pos_mul_lt he (8 + ∫ v, decay v)
  refine ⟨(δ^5)⁻¹,by positivity,?_⟩
  filter_upwards [near] with s hs
  exact (weighted_lOne d (h.normal _ hs.1.le) (h.normal _ le_rfl)
    (h.cap_all _ hs.1.le) h.initial_cap).trans (add_le_add b.le le_rfl)

theorem R_small : TraceEnergy.Small (fun s => R (f s) - R (f 0)) := by
  have b : TraceEnergy.Small (fun s => sqDistance (f s) (f 0)) := by
    refine (h.lOne_small m).transfer fun ε he => ⟨M,zero_lt_one.trans_le h.one,?_⟩
    filter_upwards [near] with s hs
    exact (sqDistance_est (h.cap_all _ hs.1.le) h.initial_cap).2.trans (le_add_of_nonneg_left he.le)
  refine (b.add_vanish h.cross_zero).transfer fun ε he => ⟨1,one_pos,?_⟩
  filter_upwards [near] with s hs
  rw [R_diff (h.cap_all _ hs.1.le) h.initial_cap,one_mul]
  exact le_add_of_nonneg_left he.le

theorem sq_zero : Tendsto (fun s => sqDistance (f s) (f 0)) (𝓝[>] 0) (𝓝 0) := by
  have b := ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul
    (loss γ M N * N)).sub h.cross_zero
  rw [mul_zero,sub_zero] at b
  refine squeeze_zero' (.of_forall fun _ => sqDistance_nn _ _) ?_ b
  filter_upwards [near] with s hs
  simp only [id_eq]
  linarith only [(h.energy m).initial (h.R_small m) hs,
    R_diff (h.cap_all _ hs.1.le) h.initial_cap]

theorem lOne_zero : Tendsto (fun s => lOne ((f s).val - (f 0).val)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,d,b⟩ := exists_pos_mul_lt (half_pos he) (8 + ∫ v, decay v)
  have k := (h.sq_zero m).const_mul (δ^5)⁻¹
  rw [mul_zero] at k
  filter_upwards [near,k.eventually (gt_mem_nhds (half_pos he))] with s hs hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (lOne_nn _)]
  have w := weighted_lOne d (h.normal _ hs.1.le) (h.normal _ le_rfl)
    (h.cap_all _ hs.1.le) h.initial_cap
  exact w.trans_lt ((add_lt_add b ((mul_le_mul_of_nonneg_left
    (W_le (h.cap_all _ hs.1.le) h.initial_cap) (by positivity)).trans_lt hk)).trans_eq (add_halves ε))

omit m in
theorem reference (i : HighMoment γ (f 0)) : Reference γ f a := by
  obtain ⟨N,n⟩ := h.moments i
  refine ⟨h.regular ?_ ⟨M,h.one,h.cap_all⟩,h.lower,h.upper,h.normal,h.equation⟩
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with e|e
  · subst t
    have z : ContinuousWithinAt (fun s => lOne ((f s).val - (f 0).val)) (Ioi 0) 0 := by
      simpa [ContinuousWithinAt,lOne] using h.lOne_zero n
    simpa [ContinuousWithinAt,lOne] using continuousWithinAt_Ioi_iff_Ici.mp z
  exact (h.lOne_pos e).mono_left nhdsWithin_le_nhds

end KacLandau.SmoothSolution
end
