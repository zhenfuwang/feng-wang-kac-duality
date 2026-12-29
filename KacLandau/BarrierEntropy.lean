import KacLandau.BarrierEntropyLimit
import KacLandau.EntropyLower

/-!
# Appendix A. Entropy inequality for the limiting weak solution

The entropy balance of the positive smooth regularizations is an explicit
input. Its heat term is nonnegative. We pass the two other terms to the
limit using the same subnet as for the integrated weak equation.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n : ℕ} {γ M T t : ℝ} {χ : ℝ → ℝ}
  {F : ℕ → ℝ → PDF (Config n)} {G : ℝ → PDF (Config n)}
  {P : ℕ → PDF (Config n)} {P₀ : PDF (Config n)}

def heat (g : PDF (Config n)) :=
  ∫ x, (∑ i : Fin n, ∑ a : Axis,
    (fderiv ℝ g.val x (Pi.single i (basis a)))^2) / g x

theorem heat_nonneg (g : PDF (Config n)) : 0 ≤ heat g :=
  integral_nonneg fun x => div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (g.nonneg x)

/-- The regularized entropy balance at time t, with the viscosity term. -/
def Balance (γ : ℝ) (χ : ℝ → ℝ) (F : ℕ → ℝ → PDF (Config n)) (t : ℝ) : Prop :=
  ∀ m, IntegrableOn (fun s => heat (F m s)) (Ioc 0 t) ∧
    (F m 0).entropy = (F m t).entropy + total γ χ F t m +
      radius m * ∫ s in Ioc 0 t, heat (F m s)

theorem Balance.upper (a : Balance γ χ F t) (m : ℕ) :
    (F m t).entropy + total γ χ F t m ≤ (F m 0).entropy := by
  rw [(a m).2]
  exact le_add_of_nonneg_right (mul_nonneg (radius_pos _).le
    (integral_nonneg fun s => heat_nonneg _))

theorem Convergence.inequality (h : Convergence γ χ T F G) (ht : t ∈ Icc 0 T)
    (a : Balance γ χ F t) (initial : Tendsto (fun m => (F m 0).entropy) subnet (𝓝 (G 0).entropy))
    (lower : ∀ s < (G t).entropy, ∀ᶠ m in subnet, s < (F m t).entropy) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧ dissipation γ G t ≤ liminf (total γ χ F t) subnet ∧
    (G t).entropy + dissipation γ G t ≤ (G 0).entropy := by
  have b : IsBoundedUnder (· ≤ ·) subnet (total γ χ F t) := by
    refine isBoundedUnder_of_eventually_le
      (a := (G 0).entropy - (G t).entropy + 2) ?_
    filter_upwards [initial.eventually (gt_mem_nhds
      (show (G 0).entropy < (G 0).entropy + 1 by linarith)),
      lower ((G t).entropy - 1) (by linarith)] with m hm hm'
    linarith [a.upper m]
  obtain ⟨sup,d,e,_⟩ := h.lower ht b
  refine ⟨sup,d,e,?_⟩
  rw [← le_sub_iff_add_le']
  refine sup.2 ?_
  intro z hz
  obtain ⟨k,u,r,rfl⟩ := mem_iUnion.mp hz
  obtain ⟨l,p⟩ := h.fixed ht (show Step γ k u from r)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have q := initial.sub_const ((G t).entropy - δ)
  rw [show (G 0).entropy - (G t).entropy + δ =
    (G 0).entropy - ((G t).entropy - δ) by ring]
  refine le_of_tendsto_of_tendsto l q ?_
  filter_upwards [p,lower ((G t).entropy - δ) (by linarith)] with m hm hn
  linarith [a.upper m]

/-- The entropy inequality of Appendix A in the variational formulation,
using the limit and regularizations from the forward weak equation.
Energy convergence is explicit because the ambient space is noncompact. -/
theorem appendix_entropy (h : Approximation γ χ T P F) (c : Cut χ) (ht : t ∈ Icc 0 T)
    (hm : 1 ≤ M) (cap : ∀ m s, s ∈ Icc 0 T → ∀ᵐ x, F m s x ≤ M)
    (q : ∀ x, G t x ≤ M) (ei : ∀ m, Integrable energy (F m t).prob)
    (ej : Integrable energy (G t).prob)
    (e : Tendsto (fun m => ∫ x, energy x ∂(F m t).prob) subnet (𝓝 (∫ x, energy x ∂(G t).prob)))
    (lim : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T))
    (reg : ∀ m, ∀ s ∈ Ioc 0 T, Regular γ (radius m) χ (F m s))
    (finite : ∀ m, IntegrableOn (fun s => production γ (radius m) χ (F m s)) (Ioc 0 T))
    (a : Balance γ χ F t) (initial : Tendsto (fun m => (F m 0).entropy) subnet (𝓝 (G 0).entropy)) :
    IsLUB (⋃ k, costs γ G t k) (dissipation γ G t) ∧
    0 ≤ dissipation γ G t ∧ dissipation γ G t ≤ liminf (total γ χ F t) subnet ∧
    (G t).entropy + dissipation γ G t ≤ (G 0).entropy := by
  have u : Convergence γ χ T F G := ⟨c,reg,finite,
    fun m _ i => weak_pairing (fun _ d k => (h m).cont d k)
      (zero_lt_one.trans_le hm) (cap m) i,lim⟩
  exact u.inequality ht a initial (fun s hs => entropy_lower hm (fun m => cap m t ht) q ei ej
    (fun g i => (lim g i).tendsto_at ht) e hs)

end KacLandau.Barrier.Entropy
end
