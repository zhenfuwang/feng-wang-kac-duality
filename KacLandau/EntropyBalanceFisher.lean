import KacLandau.EntropyBalanceSelection

/-!
# Finiteness of the classical angular Fisher information

The boundedness of the variational problem forces every spatial square
to be integrable at almost every time. An auxiliary rate whose cutoff
lies strictly inside the forbidden radius makes each payoff continuous.
-/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ t : ℝ} {χ : ℝ → ℝ} {g : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem Field.payoff_int (u : Field n k) (γ : ℝ) (a : SmoothPositive g) (c : Cut χ)
    (l : Label n) : Integrable (payoff γ l (u.val l) g.val) := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  let w := rate γ (radius m) χ l
  let f := u.val l
  have h : Continuous w := rate_cont γ (radius_pos m) c.cont c.near l
  have q : Continuous f := (u.smooth l).continuous
  have k2 : HasCompactSupport (fun x => f x ^ 2) :=
    (u.compact l).comp_left (g := fun x : ℝ => x^2) (by simp)
  have i : Integrable (fun x => w x * (2 * f x * tangent l g.val x - f x ^ 2 * g x)) :=
    (h.mul (((q.const_mul 2).mul (tangent_cont l (a.smooth.of_le (by decide)))).sub
      ((q.pow 2).mul a.smooth.continuous))).integrable_of_hasCompactSupport
      (((u.compact l).mul_left.mul_right.sub k2.mul_right).mul_left)
  refine i.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport (u.val l)
  · have z := (le_div_iff₀ (radius_pos m)).mpr
      (show 2 * radius m ≤ ‖rel l x‖ by linarith [u.away l x hx])
    simp only [payoff,w,rate,c.far _ z,one_mul,fullRate,f]
  simp [payoff,f,image_eq_zero_of_notMem_tsupport hx]

theorem law_of_bound (a : SmoothPositive g) (c : Cut χ) {B : ℝ}
    (b : ∀ k (u : Field n k), (∫ x, u.cost γ x ∂g.prob) ≤ B) : SmoothLaw γ g := by
  refine ⟨a,fun l => ?_⟩
  let v (j) (k : ℕ) := payoff γ j ((recovery a k).val j) g.val
  have i (j k) : Integrable (v j k) := (recovery a k).payoff_int γ a c j
  have p (j k) (x : Config n) : 0 ≤ v j k x := by
    unfold v
    rw [recovery_payoff]
    exact mul_nonneg (mask_factor _ _ _).1 (div_nonneg
      (mul_nonneg (full_nn _ _ _) (sq_nonneg _)) (g.nonneg x))
  refine (integral_limit_bound (u := v l) (C := B) (ae_of_all _ fun x => ?_)
    (i l) (fun k => ae_of_all _ (p l k)) (fun k => ?_)).1
  · simp only [v,recovery_payoff]
    by_cases h : 0 < ‖rel l x‖
    · have r := mask_lim l h
      simpa only [show (2:ℝ)*1-1^2 = 1 by norm_num,one_mul] using
        ((r.const_mul 2).sub (r.pow 2)).mul_const (square l (fullRate γ l) g.val x)
    have z := norm_le_zero_iff.mp ((firstV_norm l x).trans (le_of_not_gt h))
    simp [square,tangent,z]
  refine le_trans ?_ (b k (recovery a k))
  rw [(recovery a k).payoff_eq γ a c]
  exact single_le_sum (f := fun j => ∫ x, v j k x)
    (fun j _ => integral_nonneg (p j k)) (mem_univ l)

theorem ae_law (c : Cut χ) (p : PairContinuous t G)
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), SmoothPositive (G s))
    (b : BddAbove (⋃ k, costs γ G t k)) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 t), SmoothLaw γ (G s) := by
  obtain ⟨B,r⟩ := b
  let z : Field n 0 := ⟨fun _ => 0,fun _ => contDiff_const,
    fun _ => by unfold HasCompactSupport; simp, fun _ _ h => by simp at h⟩
  obtain ⟨f,q⟩ := countable_values ⟨0,z⟩ (fixedValue γ G)
    (fun i => p _ (i.2.int γ c))
  choose k v h using finite_selection γ c p f
  let u (m) := value G (v m)
  have i (m) : IntegrableOn (u m) (Ioc 0 t) :=
    ((h m).2.1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have pn (m) : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] u m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((h m).2.2 s (Ioc_subset_Icc_self hs)).1
  have w (m) : (∫ s in Ioc 0 t, u m s) ≤ B :=
    r (mem_iUnion.mpr ⟨k m,v m,(h m).1,rfl⟩)
  let R (s : ℝ) := ⨆ j, ENNReal.ofReal (fixedValue γ G (f j) s)
  have mR : AEMeasurable R (volume.restrict (Ioc 0 t)) := by
    refine AEMeasurable.iSup fun j => AEMeasurable.ennreal_ofReal ?_
    exact ((p _ ((f j).2.int γ c)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.aemeasurable
  have bd : (∫⁻ s in Ioc 0 t, R s) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun m => (i m).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine iSup_le fun j => le_liminf_of_le (h := ?_)
      filter_upwards [eventually_gt_atTop j] with m hm
      exact ENNReal.ofReal_le_ofReal (((h m).2.2 s (Ioc_subset_Icc_self hs)).2 j hm)
    refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun m => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (i m) (pn m)]
    exact ENNReal.ofReal_le_ofReal (w m)
  filter_upwards [ae_lt_top' mR (bd.trans_lt ENNReal.ofReal_lt_top).ne,a,
    ae_restrict_mem measurableSet_Ioc] with s hs ha hst
  refine law_of_bound ha c (B := (R s).toReal) fun l v => ?_
  by_contra! bad
  obtain ⟨j,hj⟩ := q s (Ioc_subset_Icc_self hst) (R s).toReal ⟨l,v⟩ bad
  exact hj.not_ge ((ENNReal.ofReal_le_iff_le_toReal hs.ne).mp
    (le_iSup (fun j => ENNReal.ofReal (fixedValue γ G (f j) s)) j))

end KacLandau.Barrier.Entropy
end
