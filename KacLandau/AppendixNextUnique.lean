import KacLandau.AppendixNextAverage
import KacLandau.AppendixNextPrice

/-! # Uniqueness in the bounded integrated class for all collision exponents

Averaging over disjoint transition layers makes the localization error
vanish even at the Coulomb endpoint. The energy estimate then forces
the difference to vanish at each time, including the terminal time.
-/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

variable {M γ T : ℝ} {u : ℝ → Config n → ℝ}
  {W : Label n → Config n → ℝ}

theorem avg_cost (lo : -3 ≤ γ) (hi : γ ≤ 1) (k : ℕ) :
    Tendsto (fun m => ∫ x, price l (avg k m) (rate γ l) x) atTop (𝓝 0) := by
  obtain ⟨D,d⟩ := layer_cost l lo hi k
  have z := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const D
  rw [zero_mul] at z
  refine squeeze_zero' (Eventually.of_forall fun m => integral_nonneg
    (fun x => mul_nonneg (rate_nn l γ x) (sq_nonneg _))) ?_ z
  filter_upwards [eventually_gt_atTop 0] with m hm
  have i (j) := patch_int l γ (layer_diff k (width j)) (layer_compact k (width j))
    (layer_away n k (width_pos _))
  simp only [avg_price,integral_const_mul]
  rw [integral_finsetSum _ (fun j _ => i (j+m))]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun j _ => d (width (j+m)) (width_pos _) (width_le _))) (sq_nonneg _)).trans_eq ?_
  have p : (m:ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Function.comp_apply]
  field_simp

theorem avg_limit (k : ℕ) (i : Integrable (fun x => f x ^ 2)) :
    Tendsto (fun m => ∫ x, avg k m x ^ 2 * f x ^ 2) atTop
      (𝓝 (∫ x, shellCut k x ^ 2 * f x ^ 2)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    (fun j => (((avg_diff j k).continuous.pow 2).aestronglyMeasurable.mul i.1)) i
    (fun j => ae_of_all _ fun x => ?_)
    ((avg_lim n k).mono fun x hx => (hx.pow 2).mul_const _)
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (avg_range j k x) (n := 2)

theorem Flow.zero (h : Flow γ M T u) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∀ᵐ x, u t x = 0 := by
  have i := square_int (h.int t) (h.cap t ht)
  have z (k : ℕ) : ∀ᵐ x, shellCut k x ^ 2 * u t x ^ 2 = 0 := by
    have v := ((tendsto_finsetSum (Finset.univ (α := Label n)) (fun l _ =>
      avg_cost l lo hi k)).const_mul (4*M^2)).const_mul t
    rw [Finset.sum_const_zero,mul_zero,mul_zero] at v
    have y := le_of_tendsto_of_tendsto (avg_limit k i) v
      (Eventually.of_forall fun m => patch_energy h (avg_diff m k) (avg_compact m k)
        (avg_away m n k) (avg_range m k) ht)
    have a (x) := mul_nonneg (sq_nonneg (shellCut k x)) (sq_nonneg (u t x))
    exact (integral_eq_zero_iff_of_nonneg a (moll_mul_int i
      ((shellCut_smooth k).continuous.pow 2) (sq_compact (shellCut_support k)))).mp
      (y.antisymm (integral_nonneg a))
  filter_upwards [ae_all_iff.mpr z] with x hx
  obtain ⟨k,e⟩ := shellCut_one x
  simpa [e] using hx k

end KacLandau.Barrier.Entropy.Root.Uniqueness
end

noncomputable section
open MeasureTheory Set
namespace KacLandau
open Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {γ T M : ℝ} {P : PDF (Config n)} {F G : ℝ → PDF (Config n)}

theorem IntegratedWeak.same_density
    (a : IntegratedWeak (landauMaster γ n) T P F)
    (b : IntegratedWeak (landauMaster γ n) T P G)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∀ᵐ x, F t x = G t x := by
  obtain ⟨_,h⟩ := flow a b lo hi p
  exact (h.zero lo hi ht).mono fun _ hx => sub_eq_zero.mp hx

theorem IntegratedWeak.unique_master (a : IntegratedWeak (landauMaster γ n) T P F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T) :
    UniqueIntegrated (landauMaster γ n) T P F := by
  refine ⟨a,fun G b => ?_⟩
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht => b.same_density a lo hi p ht

theorem IntegratedWeak.entropy_antitone (a : IntegratedWeak (landauMaster γ n) T P F)
    (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T) (ip : Integrable energy P.prob) :
    AntitoneOn (fun t => (F t).entropy) (Icc 0 T) :=
  (a.unique_master lo hi p).entropy_antitone lo hi ip

theorem Appendix.well_posed (lo : -3 ≤ γ) (hi : γ ≤ 1) (p : 0 < T)
    (b : ∀ᵐ x, P x ≤ M) :
    ∃ G, UniqueIntegrated (landauMaster γ n) T P G := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := P)
    (lt_max_of_lt_left (show (0:ℝ) < 1 by norm_num))
    (b.mono fun _ hx => hx.trans (le_max_right _ _))
  have r := collision_reversible γ n
  have d := collision_conservative γ n
  choose F l using a.exists_limit r (shells n) (fun j i => d _ (shell_radial n i) j)
  have q := master_consistent lo hi n
  have z := (integrated_iff p (fun φ v k => (q φ v k).int')).mpr (q.weak l)
  exact ⟨F,z.unique_master lo hi p⟩

end KacLandau
end
