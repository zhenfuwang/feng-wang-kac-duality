import KacLandau.JointFisherWeak

/-! # Hilbert space characterization and exact squared score norm -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau
variable {n : ℕ} {M T t : ℝ} {P Q : PDF (Config n)} {F : ℝ → PDF (Config n)}


namespace JointFisher
open scoped RealInnerProductSpace

private theorem dense_aux {X E : Type} [MeasureSpace X] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ]
    (w : Lp E 2 μ) {ε : ℝ} (p : 0 < ε) :
    ∃ (g : X → E) (j : MemLp g 2 μ), HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
      ‖w - j.toLp g‖ ≤ ε := by
  obtain ⟨g,k,d,b⟩ := (Lp.memLp w).exist_eLpNorm_sub_le (by norm_num) (by norm_num) p
  have j : MemLp g 2 μ := d.continuous.memLp_of_hasCompactSupport k
  refine ⟨g,j,k,d.of_le (by norm_cast),?_⟩
  rw [Lp.norm_def]
  apply le_trans _ (ENNReal.toReal_ofReal p.le).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) b
  filter_upwards [Lp.coeFn_sub w (j.toLp g),j.coeFn_toLp] with x u r
  rw [u,Pi.sub_apply,Pi.sub_apply,r]

theorem dense (w : Scores P) {ε : ℝ} (p : 0 < ε) :
    ∃ v : Field n, ‖w - v.image P‖ ≤ ε := by
  obtain ⟨g,j,k,d,b⟩ := dense_aux w p
  let v : Field n := ⟨assemble ∘ g,assemble.contDiff.comp d,
    k.comp_left (map_zero _)⟩
  refine ⟨v,?_⟩
  have e : v.image P = j.toLp g := by
    apply Lp.ext
    filter_upwards [v.image_ae P,j.coeFn_toLp] with x i y
    rw [i,y]
    exact flatten_assemble _
  rwa [e]

namespace WeakScore

variable {w : Scores P} (h : WeakScore P w)
include h

theorem gap (v : Field n) :
    (∫ x, integrand v x ∂P.prob) = ‖w‖^2 - ‖w + v.image P‖^2 := by
  rw [v.objective,norm_add_sq_real,h v]
  ring

theorem eq : P.jointFisher = ENNReal.ofReal (‖w‖^2) := by
  have a : P.jointFisher ≤ ENNReal.ofReal (‖w‖^2) := by
    rw [le_iff (sq_nonneg _)]
    intro v
    rw [h.gap]
    exact sub_le_self _ (sq_nonneg _)
  have b := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a
  refine le_antisymm a ((ENNReal.ofReal_le_iff_le_toReal b).mpr ?_)
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨v,j⟩ := dense (-w) (Real.sqrt_pos.mpr p)
  rw [neg_sub_left,norm_neg,add_comm] at j
  have z := pow_le_pow_left₀ (norm_nonneg _) j 2
  rw [Real.sq_sqrt p.le] at z
  have k := le v b
  rw [h.gap v] at k
  linarith

theorem eq_integral :
    P.jointFisher = ENNReal.ofReal (∫ x, ‖w x‖^2 ∂P.prob) := by
  rw [h.eq,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end WeakScore

theorem finite_iff : P.jointFisher ≠ ⊤ ↔ ∃ w : Scores P, WeakScore P w := by
  constructor
  · exact fun h => (weak_of_finite h).imp (fun _ k => k.1)
  rintro ⟨w,d⟩
  rw [d.eq]
  exact ENNReal.ofReal_ne_top

end JointFisher

end KacLandau
end
