import KacLandau.ParabolicSpaceBasic

/-! # An elliptic L² estimate for stationary distributional solutions -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {A : Index n → Index n → Config n → ℝ}
    {F : Index n → Config n → ℝ} {κ : ℝ}

def EquilibriumEq (A : Index n → Index n → Config n → ℝ)
    (F : Index n → Config n → ℝ) (g u : Config n → ℝ) :=
  ∀ ψ, CoreTest ψ →
    (∫ x, g x * ψ x) = ∑ i, ((∑ j, ∫ x, A i j x * u x * dir (unit i) (dir (unit j) ψ) x)
      + ∫ x, F i x * dir (unit i) ψ x)

structure Diffusion (κ : ℝ) (A : Index n → Index n → Config n → ℝ) : Prop where
  kp : 0 < κ
  smooth : ∀ i j, ContDiff ℝ ∞ (A i j)
  elliptic : Elliptic κ A
  lip : ∃ C : ℝ≥0, ∀ i j, LipschitzWith C (A i j)

theorem translate_test (m : ℕ) (x : Config n) : CoreTest (translate m x) :=
  ⟨(((ballBump m).contDiff.comp energy_smooth).div_const _).comp
    (contDiff_const.sub contDiff_id),translate_compact m x⟩

theorem EquilibriumEq.zero (q : EquilibriumEq A F g u)
    (h : Diffusion κ A) (p : Localized u) (f : ∀ i, Localized (F i)) (m : ℕ) (x : Config n) :
    rhs unit m A F g u x = 0 := by
  rw [rhs_test unit m (fun i j => (p.mul (h.smooth i j)).int) (fun i => (f i).int) g x,Hierarchy.Bridge.Moll.action]
  have z := q _ (translate_test m x)
  simp only [dir_dir _ _ _ (translate_test m x).two] at z
  exact sub_eq_zero.mpr z

theorem EquilibriumEq.gradient (q : EquilibriumEq A F g u)
    (h : Diffusion κ A) (p : Localized u) (f : ∀ i, Localized (F i)) (l : Localized g)
    (i : Index n) : ∃ v, Localized v ∧ WeakDir (unit i) u v := by
  obtain ⟨C,b⟩ := h.lip
  let V (m : ℕ) := dir (unit i) (mollify m u)
  have a (m) : MemLp (V m) 2 volume :=
    (dir_cont _ (smooth m p.int)).memLp_of_hasCompactSupport
      (dir_compact _ (p.compact.convolution _ (kernel_compact m)))
  let D (m) := (a m).toLp (V m)
  have bound (m) : ‖D m‖ ≤ √(Hierarchy.Bridge.Moll.budget unit C κ F g u / κ^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,l2_prod]
    have o := estimate unit m p.int p.lp p.compact (fun i j => (p.mul (h.smooth i j)).int)
      b h.kp.le h.elliptic (fun i => (f i).int) (fun i => (f i).lp) l.int l.lp
    simp only [q.zero h p f,mul_zero,integral_zero,zero_add] at o
    simp only [← sq]
    refine le_trans ?_ ((le_div_iff₀ (sq_pos_of_pos h.kp)).mpr ((mul_comm _ _).le.trans o))
    exact Finset.single_le_sum (f := fun j => Hierarchy.Bridge.Moll.square
      (dir (unit j) (mollify m u))) (fun _ _ => square_nn _) (Finset.mem_univ i)
  obtain ⟨v,r⟩ := hilbert_subnet bound
  suffices y : WeakDir (unit i) u v from y.localize p.compact (Lp.memLp _)
  intro ψ c
  obtain ⟨B,gB⟩ := (c.der (unit i)).compact.exists_bound_of_continuous
    (c.der (unit i)).smooth.continuous
  have j := fixed_pair p.int p.lp (c.der (unit i)).lp gB
  have t := r (c.lp.toLp ψ)
  rw [hilbert_pair] at t
  refine tendsto_nhds_unique t ((j.neg.mono_left subnet_le).congr fun m => ?_)
  change _ = ⟪(a m).toLp _,c.lp.toLp _⟫
  rw [l2_prod]
  exact neg_eq_iff_eq_neg.mpr (parts (unit i) (smooth m p.int)
    (p.compact.convolution _ (kernel_compact m)) c.one)

end KacLandau.Parabolic.Interior
end
