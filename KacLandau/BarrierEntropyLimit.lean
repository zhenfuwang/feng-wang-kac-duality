import KacLandau.BarrierEntropyTests

/-!
# Lower semicontinuity of the integrated entropy production

We use the distributional variational definition of the dissipation on the
limit density. Each individual test is eventually dominated by the actual
squared angular log derivatives of the regularizations. The dual values
increase to the full variational dissipation as the excluded radii shrink.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ T t : ℝ} {χ : ℝ → ℝ}
  {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

def action (G : ℝ → PDF (Config n)) (t : ℝ) (u : ℝ → Config n → ℝ) :=
  ∫ s in Ioc 0 t, value G u s

def costs (γ : ℝ) (G : ℝ → PDF (Config n)) (t : ℝ) (k : ℕ) :=
  action G t '' {u | Step γ k u}

def dissipation (γ : ℝ) (G : ℝ → PDF (Config n)) (t : ℝ) :=
  sSup (⋃ k, costs γ G t k)

theorem zero_cost : 0 ∈ costs γ G t k := by
  exact ⟨fun _ _ => 0,Step.zero,by simp [action,value]⟩

theorem costs_mono : Monotone (costs γ G t) := by
  rintro j m e _ ⟨u,h,rfl⟩
  exact ⟨u,Step.increase h e,rfl⟩

theorem truncation (h : BddAbove (⋃ k, costs γ G t k)) :
    Monotone (fun k => sSup (costs γ G t k)) ∧
    Tendsto (fun k => sSup (costs γ G t k)) atTop (𝓝 (dissipation γ G t)) := by
  have b (m) := h.mono (subset_iUnion (costs γ G t) m)
  have a : Monotone (fun k => sSup (costs γ G t k)) :=
    fun _ _ e => csSup_le ⟨0,zero_cost⟩ fun _ hx => le_csSup (b _) (costs_mono e hx)
  refine ⟨a,tendsto_atTop_isLUB a ⟨?_,?_⟩⟩
  · rintro _ ⟨m,rfl⟩
    exact csSup_le ⟨0,zero_cost⟩ fun _ hx => le_csSup h (mem_iUnion.mpr ⟨m,hx⟩)
  intro z hz
  refine csSup_le ⟨0,mem_iUnion.mpr ⟨0,zero_cost⟩⟩ fun x hx => ?_
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  exact (le_csSup (b m) hm).trans (hz (mem_range_self m))

def total (γ : ℝ) (χ : ℝ → ℝ) (F : ℕ → ℝ → PDF (Config n)) (t : ℝ) (m : ℕ) :=
  ∫ s in Ioc 0 t, production γ (radius m) χ (F m s)

structure Convergence (γ : ℝ) (χ : ℝ → ℝ) (T : ℝ) (F : ℕ → ℝ → PDF (Config n))
    (G : ℝ → PDF (Config n)) : Prop where
  cut : Cut χ
  regular : ∀ m, ∀ s ∈ Ioc 0 T, Regular γ (radius m) χ (F m s)
  finite : ∀ m, IntegrableOn (fun s => production γ (radius m) χ (F m s)) (Ioc 0 T)
  approx : ∀ m, PairContinuous T (F m)
  limit : ∀ φ : Config n → ℝ, Integrable φ →
    TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
      (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T)

theorem Convergence.fixed (h : Convergence γ χ T F G) (ht : t ∈ Icc 0 T)
    {u : ℝ → Config n → ℝ} (r : Step γ k u) :
    Tendsto (fun m => action (F m) t u) subnet (𝓝 (action G t u)) ∧
    ∀ᶠ m in subnet, action (F m) t u ≤ total γ χ F t m := by
  have q : PairContinuous T G := fun φ i =>
    (h.limit _ i).continuousOn (Frequently.of_forall fun m => h.approx m φ i)
  have j (m : ℕ) := r.integrable h.cut (h.approx m)
  refine ⟨integral_uniform j (r.integrable h.cut q) (r.uniform h.cut h.limit) ht,?_⟩
  filter_upwards [(radius_lim.mono_left subnet_le).eventually
    (gt_mem_nhds (half_pos (radius_pos k)))] with m hm
  refine integral_mono_ae ((j m).mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    ((h.finite m).mono_set (Ioc_subset_Ioc_right ht.2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact r.le h.cut hm (h.regular m s ⟨hs.1,hs.2.trans ht.2⟩) s

/-- Lower semicontinuity along the same subnet used to pass the weak equation
to the limit. A finite upper bound on the approximating entropy production
ensures all the real suprema used here are defined. -/
theorem Convergence.lower (h : Convergence γ χ T F G) (ht : t ∈ Icc 0 T)
    (b : IsBoundedUnder (· ≤ ·) subnet (total γ χ F t)) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧ dissipation γ G t ≤ liminf (total γ χ F t) subnet ∧
    Monotone (fun k => sSup (costs γ G t k)) ∧
    Tendsto (fun k => sSup (costs γ G t k)) atTop (𝓝 (dissipation γ G t)) := by
  have e : liminf (total γ χ F t) subnet ∈ upperBounds (⋃ k, costs γ G t k) := by
    intro z hz
    obtain ⟨k,u,r,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨l,p⟩ := h.fixed ht (show Step γ k u from r)
    exact l.liminf_eq.symm.le.trans
      (liminf_le_liminf p l.isBoundedUnder_ge b.isCoboundedUnder_ge)
  have a : 0 ∈ ⋃ k, costs γ G t k := mem_iUnion.mpr ⟨0,zero_cost⟩
  have y := isLUB_csSup ⟨0,a⟩ ⟨_,e⟩
  exact ⟨y,y.1 a,y.2 e,truncation ⟨_,e⟩⟩

end KacLandau.Barrier.Entropy
end
