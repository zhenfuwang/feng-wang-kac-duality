import KacLandau.ParabolicSpaceEvaluation

/-! # Classical space-time regularity at every positive time -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

variable {W : ℕ → ℝ → Space (Config n)} {t M : ℝ} {F : ℝ → PDF (Config n)}
    {D : (Config n → ℝ) → Config n → ℝ}

def packet {L : Generator (Config n)} (d : Core L) (pw : Powers L W)
    (r : ℕ) (t : ℝ) : graph d :=
  if h : 0 < t then ⟨jet W r t,jet_relation pw h r⟩ else 0

theorem packet_eq {L : Generator (Config n)} (d : Core L) (pw : Powers L W)
    (r : ℕ) (ht : 0 < t) : (packet d pw r t).val = jet W r t := by simp [packet,ht]

theorem packet_deriv {L : Generator (Config n)} (d : Core L) (pw : Powers L W)
    (h : Strong M F W) (r : ℕ) (ht : 0 < t) :
    HasDerivAt (packet d pw r) (packet d pw (r+1) t) t := by
  have a : HasDerivAt (jet W r) (jet W (r+1) t) t := by
    rw [hasDerivAt_pi]
    exact fun i => h.derivative (i.val+r) t ht
  rw [hasDerivAt_iff_tendsto_slope,tendsto_subtype_rng,packet_eq d pw _ ht]
  refine (hasDerivAt_iff_tendsto_slope.mp a).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs
  simp only [slope_def_module,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    packet_eq _ _ _ ht,packet_eq _ _ _ (show 0 < s from hs)]

def stateValue (W : ℕ → ℝ → Space (Config n)) (r : ℕ) (t : ℝ) := valueAt (W r t)

variable (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r)
    (pw : Powers (regularized γ ε χ n) W) (h : Strong M F W)
include p c nn pw h

theorem Differential.positive (y : Differential D) (r : ℕ) (ht : 0 < t) (x : Config n) :
    ContinuousAt (fun z : ℝ × Config n => D (stateValue W r z.1) z.2) (t,x) ∧
    HasDerivAt (fun s => D (stateValue W r s) x) (D (stateValue W (r+1) t) x) t := by
  obtain ⟨m,l⟩ := shell_near x
  obtain ⟨B,q⟩ := y.evaluation p c nn (shell_test _ m)
  let u (r : ℕ) (s : ℝ) := B (packet (smooth_core c) pw r s)
  have e (r) (s : ℝ) (hs : 0 < s) (v : Config n) :
      u r s v = shellCut m v * D (stateValue W r s) v := by
    simp only [u,q,packet_eq _ _ _ hs,jet,Fin.val_zero,zero_add,stateValue]
  have a : HasDerivAt (u r) (u (r+1) t) t :=
    B.hasFDerivAt.comp_hasDerivAt t (packet_deriv _ _ h r ht)
  constructor
  · refine ((a.continuousAt.comp continuousAt_fst).eval continuousAt_snd).congr ?_
    filter_upwards [continuousAt_fst (Ioi_mem_nhds ht),continuousAt_snd l] with z hz tz
    change shellCut m z.2 = 1 at tz
    simp [Function.comp,e _ z.1 hz,tz]
  have b : HasDerivAt (fun s => u r s x) (u (r+1) t x) t :=
    (BoundedContinuousFunction.evalCLM ℝ x : BC n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t a
  rw [e _ _ ht,l.eq_of_nhds,one_mul] at b
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [e _ s hs,l.eq_of_nhds,one_mul]

theorem Differential.growth (y : Differential D) (r : ℕ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, shellCut m x = 1 →
      |D (stateValue W r t) x| ≤ C / t ^ (depth n + r) := by
  obtain ⟨B,q⟩ := y.evaluation p c nn (shell_test n m)
  let K (j : Fin (depth n + 1)) := (2*(j.val+r:ℕ):ℝ)^(j.val+r) * √M
  let A := ∑ j, K j
  have z (j) : 0 ≤ K j := by unfold K; positivity
  have b : 0 ≤ A := Finset.sum_nonneg fun j _ => z j
  refine ⟨‖B‖ * A,by positivity,fun s hs x hx => ?_⟩
  have i : ‖packet (smooth_core c) pw r s‖ ≤ A / s ^ (depth n+r) := by
    change ‖(packet (smooth_core c) pw r s).val‖ ≤ _
    rw [packet_eq _ _ _ hs.1]
    have ps := hs.1
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A / s ^ (depth n+r))).mpr
    intro j
    refine (h.bound _ _ ps).trans ?_
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div₀ b (Finset.single_le_sum (f := K) (fun i _ => z i) (Finset.mem_univ j))
      (by positivity) (pow_le_pow_of_le_one ps.le hs.2 (Nat.add_le_add_right
        (Nat.le_of_lt_succ j.isLt) _))
  have j := ((B _).norm_coe_le_norm x).trans (B.le_opNorm (packet (smooth_core c) pw r s))
  rw [q,packet_eq _ _ _ hs.1,jet,Fin.val_zero,zero_add,hx,one_mul,Real.norm_eq_abs] at j
  rw [mul_div_assoc]
  exact j.trans (mul_le_mul_of_nonneg_left i (norm_nonneg _))

end KacLandau.Parabolic.Interior
end
