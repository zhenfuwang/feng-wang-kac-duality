import KacLandau.Moment

/-! # Scalar estimates on the half-open interval (0,1]

If r is bounded and r' ≤ C − c d, then t d(t) is arbitrarily small
arbitrarily close to zero. Indeed one may apply the mean value theorem on
[t/2,t] near the supremum of the adjusted function r(t) − Ct.

This gives control of tests frozen at good times. No derivative at zero or
absolute time-integrability of the rate needs to be assumed.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace KacLandau.TraceEnergy

def Small (u : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[>] (0:ℝ), u t ≤ ε

variable {u v r d j : ℝ → ℝ} {C c M K t : ℝ}

theorem near : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
  mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨1,mem_Ioi.mpr zero_lt_one,Subset.rfl⟩

theorem Small.transfer (a : Small u)
    (b : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), v t ≤ ε + L * u t) :
    Small v := by
  intro ε he
  obtain ⟨L,hL,w⟩ := b _ (half_pos he)
  refine ((a (ε/2/L) (by positivity)).and_eventually w).mono fun t h => ?_
  exact h.2.trans ((add_le_add le_rfl ((mul_le_mul_of_nonneg_left h.1 hL.le).trans_eq
    (mul_div_cancel₀ (ε/2) hL.ne'))).trans_eq (add_halves ε))

theorem Small.add_vanish (a : Small u) (b : Tendsto v (𝓝[>] 0) (𝓝 0)) :
    Small (fun t => u t + v t) := by
  refine a.transfer fun ε e => ⟨1,one_pos,?_⟩
  filter_upwards [b.eventually (gt_mem_nhds e)] with t ht
  linarith

theorem small_factor (e : 0 < c) (b : 0 ≤ M) (he : 0 < t) :
    ∃ η : ℝ, 0 < η ∧ η / c * M ≤ t := by
  refine ⟨t * c / (M+1),by positivity,?_⟩
  rw [div_right_comm,mul_div_cancel_right₀ _ e.ne',div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Energy inequality, pointwise at every positive time. -/
structure EnergyRate (r d : ℝ → ℝ) (M C c : ℝ) : Prop where
  pos : 0 < c
  nn : 0 ≤ C
  lower : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ r t
  upper : ∀ t ∈ Ioc (0:ℝ) 1, r t ≤ M
  nonneg : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ d t
  diff : ∀ t ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ r t
  rate : ∀ t ∈ Ioc (0:ℝ) 1, deriv r t + c * d t ≤ C

theorem change_le {u : ℝ → ℝ} {x y : ℝ} (h : x < y)
    (k : ∀ r ∈ Icc x y, DifferentiableAt ℝ u r)
    (q : ∀ r ∈ Ioo x y, deriv u r ≤ K) : u y - u x ≤ K * (y-x) := by
  obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope u (deriv u) h
    (fun t ht => (k t ht).continuousAt.continuousWithinAt)
    (fun t ht => (k t (Ioo_subset_Icc_self ht)).hasDerivAt)
  exact (div_le_iff₀ (sub_pos.mpr h)).mp (eq ▸ q r hr)

namespace EnergyRate
variable (h : EnergyRate r d M C c)
include h

theorem small : Small (fun t => t * d t) := by
  intro ε he
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨b,hb,e⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem hU near)
  let S := (fun x => r x - C*x) '' Ioc (0:ℝ) b
  have z : b ∈ Ioc (0:ℝ) b := ⟨hb,le_rfl⟩
  have p : S.Nonempty := ⟨_,mem_image_of_mem _ z⟩
  have a : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (sub_le_self _ (mul_nonneg h.nn hx.1.le)).trans (h.upper _ (e hx).2)
  obtain ⟨_,⟨t,ht,rfl⟩,k⟩ := exists_lt_of_lt_csSup p
    (sub_lt_self (sSup S) (half_pos (mul_pos h.pos he)))
  have y : t/2 ∈ Ioc (0:ℝ) b := ⟨half_pos ht.1,(half_lt_self ht.1).le.trans ht.2⟩
  have g : Icc (t/2) t ⊆ Ioc (0:ℝ) b := fun _ hx => ⟨y.1.trans_le hx.1,hx.2.trans ht.2⟩
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope r (deriv r) (half_lt_self ht.1)
    (fun s hs => (h.diff s (e (g hs)).2).continuousAt.continuousWithinAt)
    (fun s hs => (h.diff s (e (g (Ioo_subset_Icc_self hs))).2).hasDerivAt)
  have hg := e (g (Ioo_subset_Icc_self hx))
  refine ⟨x,hg.1,?_⟩
  have eq := (eq_div_iff (sub_pos.mpr (half_lt_self ht.1)).ne').mp hx'
  have l := le_csSup a (mem_image_of_mem (fun x => r x - C*x) y)
  apply le_of_mul_le_mul_left _ h.pos
  have i := mul_le_mul_of_nonneg_right (h.rate x hg.2) ht.1.le
  have w := mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg h.pos.le (h.nonneg x hg.2))
  linarith only [i,w,eq,k,l]

theorem probe_est (p : t ∈ Ioc (0:ℝ) 1) {η : ℝ} (e : 0 < η)
    (k : 0 ≤ K) (q : ∀ x ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ j x)
    (m : ∀ x ∈ Ioc (0:ℝ) 1, deriv j x ≤ η * d x + K / η * d t)
    (z : Tendsto j (𝓝[>] 0) (𝓝 (j 0))) :
    j t - j 0 ≤ η/c * (M+C) + K/η * (t * d t) := by
  refine le_of_tendsto (z.const_sub (j t)) ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds p.1)] with x hx hxt
  let u := fun s => j s + η/c * r s
  have g : Icc x t ⊆ Ioc (0:ℝ) 1 :=
    fun _ hs => ⟨(show 0 < x from hx).trans_le hs.1,hs.2.trans p.2⟩
  have l (s) (hs : s ∈ Icc x t) :
      HasDerivAt u (deriv j s + η/c * deriv r s) s :=
    (q s (g hs)).hasDerivAt.add ((h.diff s (g hs)).hasDerivAt.const_mul _)
  have a : 0 < η/c := div_pos e h.pos
  have b := change_le (u := u) (K := η/c*C + K/η*d t) hxt
    (fun s hs => (l s hs).differentiableAt) (fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      rw [(l s hs').deriv]
      have w := mul_le_mul_of_nonneg_left (h.rate s (g hs')) a.le
      have d0 := h.pos.ne'
      have eq : η/c * (c * d s) = η * d s := by field_simp
      linarith only [w,eq,m s (g hs')])
  have w := mul_le_mul_of_nonneg_right (sub_le_self t (show 0 ≤ x from le_of_lt hx))
    (mul_nonneg (div_nonneg k e.le) (h.nonneg _ p))
  have y := mul_le_of_le_one_right (mul_nonneg a.le h.nn)
    ((sub_le_self t (show 0 ≤ x from le_of_lt hx)).trans p.2)
  have z₁ := mul_le_mul_of_nonneg_left (h.upper x (g (left_mem_Icc.mpr (le_of_lt hxt)))) a.le
  have z₂ := mul_nonneg a.le (h.lower t p)
  unfold u at b
  linarith only [w,y,z₁,z₂,b]

theorem probe_small (k : 0 ≤ K) {J : ℝ → ℝ → ℝ}
    (q : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioc (0:ℝ) 1, DifferentiableAt ℝ (J t) x)
    (m : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ Ioc (0:ℝ) 1, ∀ η : ℝ, 0 < η →
      deriv (J t) x ≤ η * d x + K / η * d t)
    (z : ∀ t ∈ Ioc (0:ℝ) 1, Tendsto (J t) (𝓝[>] 0) (𝓝 (J t 0))) :
    Small (fun t => J t t - J t 0) := by
  apply h.small.transfer
  intro ε he
  have hm := (h.lower 1 ⟨zero_lt_one,le_rfl⟩).trans (h.upper _ ⟨zero_lt_one,le_rfl⟩)
  obtain ⟨η,e,w⟩ := small_factor h.pos (add_nonneg hm h.nn) he
  refine ⟨K/η+1,by positivity,?_⟩
  filter_upwards [near] with t ht
  exact (h.probe_est ht e k (q t ht) (fun x hx => m t ht x hx η e) (z t ht)).trans
    (add_le_add w (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg ht.1.le (h.nonneg t ht))))

theorem initial (s : Small (fun t => r t - r 0)) (p : t ∈ Ioc (0:ℝ) 1) :
    r t ≤ r 0 + C*t := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨x,hx,hxt,hx'⟩ := ((s ε he).and_eventually
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p.1)).and near)).exists
  have g : Icc x t ⊆ Ioc (0:ℝ) 1 := fun _ hy => ⟨hx'.1.trans_le hy.1,hy.2.trans p.2⟩
  have a := change_le (K := C) hxt (fun s hs => h.diff s (g hs)) (fun s hs => by
    have hs' := g (Ioo_subset_Icc_self hs)
    exact (le_add_of_nonneg_right (mul_nonneg h.pos.le (h.nonneg s hs'))).trans (h.rate s hs'))
  linarith only [a,hx,mul_nonneg h.nn hx'.1.le]

end EnergyRate
end KacLandau.TraceEnergy
end
