import KacLandau.ParabolicSpaceFTC

/-! # The L¹ Sobolev embedding by iterating a weighted ray identity -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {η : ℝ → ℝ} {m : ℕ}

abbrev degree (n : ℕ) := Module.finrank ℝ (Config n)
abbrev Pair := ℕ × ℕ
abbrev pick (n : ℕ) := (atTop : Filter Pair) ×ˢ (⊤ : Filter (Config n))

def gap (u : Config n → ℝ) (j : Pair) := mollify j.1 u - mollify j.2 u

theorem kernel_test (m : ℕ) : CoreTest (kernel m : Config n → ℝ) :=
  ⟨(((ballBump m).contDiff.comp energy_smooth).div_const _),kernel_compact _⟩

theorem Localized.moll (p : Localized u) (m : ℕ) : CoreTest (mollify m u) :=
  ⟨(kernel_compact _).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    p.int.locallyIntegrable (kernel_test _).smooth,p.compact.convolution _ (kernel_compact m)⟩

theorem Localized.gap (p : Localized u) (j : Pair) : CoreTest (gap u j) :=
  ⟨(p.moll _).smooth.sub (p.moll _).smooth,(p.moll _).compact.sub (p.moll _).compact⟩

theorem WeakDir.moll (h : WeakDir a u v) (p : Localized u) (m : ℕ) :
    dir a (mollify m u) = mollify m v := by
  funext x
  have e := h _ (translate_test m x)
  simp only [translate_dir,mul_neg,integral_neg,neg_neg] at e
  simp only [mollify,conv_deriv a p.int (kernel_smooth m) (kernel_compact m),convolution_mul]
  exact e.symm

theorem WeakDir.gap (h : WeakDir a u v) (p : Localized u) (j : Pair) :
    dir a (gap u j) = gap v j := by
  have e := congrArg₂ (fun f g : Config n → ℝ => f - g) (h.moll p j.1) (h.moll p j.2)
  refine Eq.trans ?_ e
  funext x
  simp only [Interior.gap,dir,fderiv_sub ((p.moll j.1).diff x) ((p.moll j.2).diff x),
    _root_.sub_apply,Pi.sub_apply]

theorem gap_one (p : Localized u) : Tendsto (fun j : Pair => lOne (gap u j)) atTop (𝓝 0) := by
  have x := (Barrier.Entropy.Root.strong p.int).comp
    (show Tendsto Prod.fst (atTop : Filter Pair) atTop by rw [← prod_atTop_atTop_eq]; exact tendsto_fst)
  have y := (Barrier.Entropy.Root.strong p.int).comp
    (show Tendsto Prod.snd (atTop : Filter Pair) atTop by rw [← prod_atTop_atTop_eq]; exact tendsto_snd)
  refine squeeze_zero (fun _ => lOne_nn _) (fun j => ?_) (by simpa using x.add y)
  have i (m) := ((int m p.int).sub p.int).abs
  unfold lOne
  rw [← integral_add (i j.1) (i j.2)]
  refine integral_mono ((int j.1 p.int).sub (int j.2 p.int)).abs ((i _).add (i _)) ?_
  intro x
  simpa only [gap,Pi.sub_apply,Pi.add_apply,Real.dist_eq,abs_sub_comm (u x)] using
    dist_triangle (mollify j.1 u x) (u x) (mollify j.2 u x)

theorem decay (r m : ℕ) (e : m+r = degree n) (p : Order r u) (h : Profile η)
    (c : CoreTest g) :
    Tendsto (fun j => ray m η g (gap u j.1) j.2) (pick n) (𝓝 0) := by
  induction r generalizing m u g η with
  | zero =>
    simp only [add_zero] at e
    subst m
    obtain ⟨C,b⟩ := ray_bound h.smooth.continuous c
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by
      simpa using ((gap_one p.loc).comp (tendsto_fst (g := (⊤ : Filter (Config n))))).const_mul C)
    rw [Real.dist_eq,sub_zero]
    exact b _ (p.loc.gap _) _
  | succ r ih =>
    have l : m+1+r = degree n := by omega
    have a := ih (m+1) l p.lower h.der c
    choose v t y using p.next
    have b := tendsto_finsetSum Finset.univ (fun i _ =>
      ih (m+1) l (t i) h (c.coord i))
    have q := (a.add b).neg.div_const (m+1:ℝ)
    simp only [Finset.sum_const_zero,zero_add,neg_zero,zero_div] at q
    refine q.congr fun j => ?_
    have eq := ray_parts (m+1) m (m+1) (fun t => by
      simpa using hasDerivAt_pow (m+1) t) h c (p.loc.gap j.1) j.2
    simp only [zero_pow (Nat.succ_ne_zero _),zero_mul,neg_zero,
      fun i => (y i).gap p.loc] at eq
    apply (div_eq_iff (by positivity : (m+1:ℝ) ≠ 0)).mpr
    linarith only [eq]

theorem gap_uniform (p : Order (degree n + 1) u) :
    Tendsto (fun j => gap u j.1 j.2) (pick n) (𝓝 0) := by
  let η : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have h : Profile η := by
    refine ⟨η.contDiff,?_⟩
    filter_upwards [lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)] with t ht
    apply η.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact ht.le.trans (le_abs_self _)
  have o : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
  have c := kernel_test (n := n) 0
  have a := decay (degree n) 0 (zero_add _) p.lower h.der c
  choose v r y using p.next
  have b := tendsto_finsetSum Finset.univ fun i _ =>
    decay _ 0 (zero_add _) (r i) h (c.coord i)
  have q := (a.add b).neg
  simp only [Finset.sum_const_zero,zero_add,neg_zero] at q
  refine q.congr fun j => ?_
  have e := ray_parts 0 0 0 (fun t => by
    simpa using hasDerivAt_const t (1:ℝ)) h c (p.loc.gap j.1) j.2
  simp only [zero_mul,zero_add,pow_zero,o,kernel_one,one_mul,fun i => (y i).gap p.loc] at e
  exact neg_eq_iff_eq_neg.mpr e

end KacLandau.Parabolic.Interior
end
