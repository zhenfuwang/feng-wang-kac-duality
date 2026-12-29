import KacLandau.SDEApproxLimit

/-!
# Conditioning the walks on the initial velocities and Wiener history

A history test may depend on the initial state and on the full driving
path up to a given tick. The conditional identity holds for every such
measurable test with values in [0,1].
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} (γ : ℝ) (m : ℕ)

def ticks (k : ℕ) (r : Sample n) := state γ m r.1 k r.2

def driven (r : Sample n) : Sample n := (r.1,path r.2)

theorem driven_meas : Measurable (driven (n := n)) :=
  measurable_fst.prodMk (path_meas.comp measurable_snd)

def History (k : ℕ) (w : Test (Sample n)) : Prop :=
  ∀ x p q, (∀ t : ℝ≥0, t ≤ k → p t = q t) → w (x,p) = w (x,q)

theorem History.mono {j k : ℕ} {w : Test (Sample n)} (h : History j w) (l : j ≤ k) :
    History k w :=
  fun x p q e => h x p q fun t a => e t (a.trans (by exact_mod_cast l))

theorem joint_past {k : ℕ} {w : Test (Sample n)} (h : History k w) (x : Config n) :
    IndepFun (fun ω => (state γ m x k ω,w (x,path ω))) (fresh k) Wiener.law := by
  let a (q : Iic (k:ℝ≥0) → ℝ) (t : ℝ≥0) := q ⟨min t k,min_le_right t (k:ℝ≥0)⟩
  have ma : Measurable a := Measurable.of_eval fun _ => measurable_pi_apply _
  let b (ω : Wiener.Path) (t : Iic (k:ℝ≥0)) := Wiener.version t ω
  have e : (fun ω => (state γ m x k ω,w (x,path ω))) =
      (fun q => (walk γ m x (a q) k,w (x,a q))) ∘ b := by
    funext ω
    have d : ∀ t : ℝ≥0, t ≤ k → path ω t = a (b ω) t := by
      intro t l
      simp [a,b,path,min_eq_left l]
    exact Prod.ext (walk_adapted γ m x _ _ k d) (h x _ _ d)
  rw [e]
  exact (Wiener.brownian.toIsPreBrownianReal.indepFun_shift k).symm.comp
    (((walk_meas γ m k).comp (measurable_const.prodMk ma)).prodMk
      (w.meas.comp (measurable_const.prodMk ma))) (measurable_pi_apply 1)

theorem batch_meas {φ : Config n → ℝ} (d : Measurable φ) :
    Measurable ((batch γ m n).apply φ) :=
  d.add (Finset.measurable_fun_sum _ fun i _ => ((batch γ m n).edges i).measurable d)

theorem fixed_condition {k : ℕ} {w : Test (Sample n)} (h : History k w) (x : Config n)
    {φ : Config n → ℝ} (d : Continuous φ) (s : HasCompactSupport φ) :
    (∫ ω, φ (state γ m x (k+1) ω) * w (x,path ω) ∂Wiener.law) =
      ∫ ω, (batch γ m n).apply φ (state γ m x k ω) * w (x,path ω) ∂Wiener.law := by
  let U (ω : Wiener.Path) := (state γ m x k ω,w (x,path ω))
  let μ := Wiener.law.map U
  have mu : Measurable U :=
    ((state_meas γ m k).comp (measurable_const.prodMk measurable_id)).prodMk
      (w.meas.comp (measurable_const.prodMk path_meas))
  have hu : HasLaw U μ Wiener.law := ⟨mu.aemeasurable,rfl⟩
  have hy := fresh_law k
  have joint : HasLaw (fun ω => (U ω,fresh k ω)) (μ.prod normal) Wiener.law := by
    refine ⟨mu.aemeasurable.prodMk hy.aemeasurable,?_⟩
    rw [(joint_past γ m h x).map_prod_eq_prod_map_map mu.aemeasurable
      hy.aemeasurable,hy.map_eq]
  let v (r : (Config n × ℝ) × ℝ) := φ (update γ m r.1.1 r.2) * r.1.2
  have vm : Measurable v := (d.measurable.comp ((update_meas γ m).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (measurable_snd.comp measurable_fst)
  obtain ⟨C,b⟩ := s.exists_bound_of_continuous d
  have i : Integrable v (μ.prod normal) := by
    rw [← joint.map_eq,integrable_map_measure vm.aestronglyMeasurable
      joint.aemeasurable]
    refine (integrable_const C).mono' (vm.comp_aemeasurable
      joint.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖φ _ * w (x,path ω)‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (w.norm_le _)).trans (b _)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff mu.aemeasurable).mpr inferInstance
  refine (joint.integral_comp vm.aestronglyMeasurable).trans ?_
  rw [integral_prod _ i]
  refine Eq.trans ?_ (hu.integral_comp (((batch_meas γ m d.measurable).comp
    measurable_fst).mul measurable_snd).aestronglyMeasurable).symm
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [v,integral_mul_const,transition]
  rfl

end KacLandau.SDE.Approx
end
