import KacLandau.ParabolicSpaceChain

/-! # Continuous local evaluation by the closed graph theorem -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

variable {L : Generator (Config n)} {W : ℕ → ℝ → Space (Config n)} {t : ℝ}

abbrev BC (n : ℕ) := BoundedContinuousFunction (Config n) ℝ

theorem core_ext (d : Continuous u) (p : Continuous v)
    (e : ∀ ψ, CoreTest ψ → (∫ x, u x * ψ x) = ∫ x, v x * ψ x) :
    u = v := by
  funext x
  refine tendsto_nhds_unique (pt d x) ((pt p x).congr fun m => ?_)
  simp only [mollify,MeasureTheory.convolution_mul]
  exact (e _ (translate_test m x)).symm

theorem bc_test (f : BC n) (q : CoreTest ψ) : Integrable (fun x => f x * ψ x) :=
  (f.continuous.mul q.smooth.continuous).integrable_of_hasCompactSupport q.compact.mul_left

theorem bc_lim {F : ℕ → BC n} {f : BC n} (q : CoreTest ψ) (h : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun j => ∫ x, F j x * ψ x) atTop (𝓝 (∫ x, f x * ψ x)) := by
  obtain ⟨C,r⟩ := h.norm.isBoundedUnder_le
  obtain ⟨j,w⟩ := eventually_atTop.mp r
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ‖ψ x‖) (Eventually.of_forall fun j => (bc_test (F j) q).1) ?_
    ((q.smooth.continuous.integrable_of_hasCompactSupport q.compact).norm.const_mul C)
      (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop j] with l hl
    exact ae_of_all _ fun x => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (((F l).norm_coe_le_norm x).trans (w l hl)) (norm_nonneg _))
  exact (((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto f).comp h).mul_const _

theorem local_map (d : Core L) (Y : graph d → Config n → ℝ)
    (r : ∀ X, Continuous (Y X)) (b : ∀ X, ∃ C, ∀ x, ‖Y X x‖ ≤ C)
    (e : ∀ ψ, CoreTest ψ → ∃ D : Space (Config n), ∀ X : graph d,
      (∫ x, Y X x * ψ x) = ⟪X.val 0,D⟫) :
    ∃ B : graph d →L[ℝ] BC n, ∀ X x, B X x = Y X x := by
  let Z (X : graph d) : BC n :=
    BoundedContinuousFunction.ofNormedAddCommGroup (Y X) (r X) _ (b X).choose_spec
  have add (X W : graph d) : Z (X+W) = Z X + Z W := by
    have h : Y (X+W) = fun x => Y X x + Y W x := by
      refine core_ext (r _) ((r _).add (r _)) fun ψ q => ?_
      obtain ⟨D,z⟩ := e ψ q
      simp only [add_mul]
      erw [integral_add (bc_test (Z X) q) (bc_test (Z W) q)]
      change (∫ x, Y (X+W) x * ψ x) = (∫ x, Y X x * ψ x) + ∫ x, Y W x * ψ x
      simp only [z,Submodule.coe_add,Pi.add_apply,inner_add_left]
    exact DFunLike.ext _ _ (congrFun h)
  have smul (a : ℝ) (X : graph d) : Z (a • X) = a • Z X := by
    have h : Y (a • X) = fun x => a * Y X x := by
      refine core_ext (r _) ((r _).const_mul _) fun ψ q => ?_
      obtain ⟨D,z⟩ := e ψ q
      simp only [mul_assoc,integral_const_mul,z,Submodule.coe_smul_of_tower,Pi.smul_apply,
        real_inner_smul_left]
    exact DFunLike.ext _ _ (congrFun h)
  let T : graph d →ₗ[ℝ] BC n := ⟨⟨Z,add⟩,smul⟩
  have j : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun U X f y z => ?_
    have eq : (fun x => f x) = Y X := by
      refine core_ext f.continuous (r X) fun ψ q => ?_
      obtain ⟨D,m⟩ := e ψ q
      have g : Tendsto (fun i => (U i).val 0) atTop (𝓝 (X.val 0)) :=
        ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp y
      rw [m]
      exact tendsto_nhds_unique (bc_lim q z)
        ((g.inner tendsto_const_nhds).congr fun i => (m (U i)).symm)
    exact DFunLike.ext _ _ (congrFun eq)
  exact ⟨⟨T,j⟩,fun _ _ => rfl⟩

end KacLandau.Parabolic.Interior
end
