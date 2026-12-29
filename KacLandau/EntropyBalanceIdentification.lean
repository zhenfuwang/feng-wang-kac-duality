import KacLandau.EntropyBalanceFisher
import KacLandau.EntropyBalanceWeak
import KacLandau.EntropyBalanceInitial

/-!
# Identification of the weak entropy dissipation

For a density that is smooth and strictly positive at almost every time the variational dissipation
equals the integral of the Cartesian logarithmic gradient square from the
paper. Both spatial and temporal integrability follow from boundedness of
the variational problem. For regularized flows converging to such a limit,
this gives the entropy inequality with the explicit untruncated matrix.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ T t : ℝ} {χ : ℝ → ℝ} {P : PDF (Config n)}
  {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}

/-- The untruncated Cartesian square, with the ordered-pair normalization. -/
def cartesianFisher (γ : ℝ) (g : PDF (Config n)) :=
  ∫ x, cartesian γ 1 (fun _ => 1) g x

theorem SmoothLaw.cartesian_eq (a : SmoothLaw γ P) : fisher γ P = cartesianFisher γ P := by
  have er (l : Label n) : rate γ 1 (fun _ => 1) l = fullRate γ l := by
    funext x
    simp [rate,fullRate]
  have h : Regular γ 1 (fun _ => 1) P := by
    refine ⟨a.smooth.of_le (by decide),a.pos,fun l => ?_⟩
    simpa only [er] using a.finite l
  simpa only [production,er,fisher,cartesianFisher]
    using production_eq_cartesian h

theorem identify (c : Cut χ) (p : PairContinuous t G)
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), SmoothPositive (G s))
    (b : BddAbove (⋃ k, costs γ G t k)) :
    IntegrableOn (fun s => fisher γ (G s)) (Ioc 0 t) ∧
    dissipation γ G t = ∫ s in Ioc 0 t, fisher γ (G s) := by
  have h := ae_law c p a b
  obtain ⟨v,r,q⟩ := select_fields γ c p
  have i (m) : IntegrableOn (value G (v m)) (Ioc 0 t) := by
    obtain ⟨_,e⟩ := r m
    exact (e.integrable c p).mono_set Ioc_subset_Icc_self
  have z : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      (∀ m, 0 ≤ value G (v m) s) ∧
        Tendsto (fun m => value G (v m) s) atTop (𝓝 (fisher γ (G s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,h] with s hs ha
    exact q s (Ioc_subset_Icc_self hs) ha
  have sup : IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) :=
    isLUB_csSup ⟨0,mem_iUnion.mpr ⟨0,zero_cost⟩⟩ b
  have g (m) : action G t (v m) ≤ dissipation γ G t := by
    obtain ⟨k,hk⟩ := r m
    exact sup.1 (mem_iUnion.mpr ⟨k,v m,hk,rfl⟩)
  obtain ⟨j,e⟩ := integral_limit_bound (μ := volume.restrict (Ioc 0 t))
    (u := fun m => value G (v m)) (g := fun s => fisher γ (G s))
    (z.mono fun _ hs => hs.2) i (fun m => z.mono fun _ hs => hs.1 m) g
  refine ⟨j,le_antisymm (sup.2 ?_) e⟩
  intro y hy
  obtain ⟨k,u,hu,rfl⟩ := mem_iUnion.mp hy
  have s : Step γ k u := hu
  refine integral_mono_ae ((s.integrable c p).mono_set Ioc_subset_Icc_self) j ?_
  filter_upwards [h] with t ht
  exact s.fisher_bound c ht

theorem identify_cartesian (c : Cut χ) (p : PairContinuous t G)
    (a : ∀ᵐ s ∂volume.restrict (Ioc 0 t), SmoothPositive (G s))
    (b : BddAbove (⋃ k, costs γ G t k)) :
    IntegrableOn (fun s => cartesianFisher γ (G s)) (Ioc 0 t) ∧
    dissipation γ G t = ∫ s in Ioc 0 t, cartesianFisher γ (G s) := by
  have e : (fun s => fisher γ (G s)) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => cartesianFisher γ (G s)) :=
    (ae_law c p a b).mono fun _ hs => hs.cartesian_eq
  obtain ⟨i,q⟩ := identify c p a b
  exact ⟨i.congr e,q.trans (integral_congr_ae e)⟩

theorem cartesian_inequality {M : ℝ} (a : ∀ m, Flow γ (radius m) χ T (F m))
    (w : IntegratedWeak (landauMaster γ n) T P G) (ht : t ∈ Icc 0 T)
    (hm : 1 ≤ M) (cap : ∀ m x, F m 0 x ≤ M) (q : ∀ x, G t x ≤ M)
    (j : Integrable energy (G 0).prob)
    (e : Tendsto (fun m => ∫ x, energy x ∂(F m 0).prob) subnet
      (𝓝 (∫ x, energy x ∂(G 0).prob)))
    (lim : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    (initial : Tendsto (fun m => (F m 0).entropy) subnet (𝓝 (G 0).entropy))
    (smo : ∀ᵐ s ∂volume.restrict (Ioc 0 t), SmoothPositive (G s)) :
    IntegrableOn (fun s => cartesianFisher γ (G s)) (Ioc 0 t) ∧
    (∫ s in Ioc 0 t, cartesianFisher γ (G s)) ≤ liminf (total γ χ F t) subnet ∧
    (G t).entropy + (∫ s in Ioc 0 t, cartesianFisher γ (G s)) ≤ (G 0).entropy := by
  obtain ⟨sup,_,l,r⟩ := entropy_inequality a w ht hm cap q j e lim initial
  have p : PairContinuous t G := fun φ i =>
    ((lim _ i).continuousOn (Frequently.of_forall fun m =>
      (a m).pair_continuous φ i)).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨i,v⟩ := identify_cartesian (a 0).cut p smo ⟨_,sup.1⟩
  rw [← v]
  exact ⟨i,l,r⟩

end KacLandau.Barrier.Entropy
end
