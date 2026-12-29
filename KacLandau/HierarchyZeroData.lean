import KacLandau.HierarchyPatchWeak

/-! # The affine correction at order zero -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness Duality Scaling Rows
variable {R N k : ℕ} {s T γ B A M : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {G : Rows.Fields R} {p q : Fin R} {S : Labels R} {φ : Velocity → ℝ}
    {σ : ℕ → ℕ} {W : ∀ N, ℝ → Test (Config N)}

theorem no_slots (N : ℕ) : prefixSet 0 N = ∅ := by
  simp [prefixSet]

theorem empty_cumulant (g : Factors N) (P : PDF Velocity) (w : Test (Config N)) :
    (∫ x, Cluster.cumulant P.prob w.val (prefixSet 0 N) x ∂(product g).prob) =
      ∫ x, w x ∂law N P.prob := by
  have y (x z : Config N) : Cluster.splice ∅ x z = z := by
    funext i
    simp [Cluster.splice]
  simp [no_slots,Cluster.cumulant,Cluster.contrast,Cluster.marginal,y]

def zeroth (f : Curve) (k : ℕ) (B : ℝ) (W : ∀ N, ℝ → Test (Config N))
    (N : ℕ) (t : ℝ) :=
  2 * B^k * (∫ x, W N t x ∂law N (f t).prob) - B^k

theorem zero_eq (g : Factors N) (t : ℝ) :
    zeroth f k B W N t =
      2 * B^k * testedCumulant g (W N) f (prefixSet 0 N) t - B^k := by
  rw [zeroth,testedCumulant,empty_cumulant]

theorem zero_time (g : Factors 0) (N : ℕ) (t : ℝ) :
    (∫ x, Compactness.scaled f (physical k B W) 0 N t x ∂(product g).prob) =
      zeroth f k B W N t := by
  simp only [Compactness.scaled,level_zero,integral_const,probReal_univ,one_smul,physical,
    signed,integral_sub (((W N t).integrable _).const_mul _) (integrable_const _),
    integral_const_mul,zeroth]

theorem zero_limit (h : Regular f a)
    (w : TestsLimit f T (physical k B W) σ v) (g : Factors 0) (hs : s ∈ Ioo 0 T) :
    Tendsto (fun j => ∫ t in s..T, zeroth f k B W (σ j) t) atTop
      (𝓝 (∫ t in s..T, Trace.productPair v g t)) := by
  have d : ∀ t ∈ Ioc s T, ∀ x, product g x ≤ 1 * (f t).tensor 0 x := by
    intros
    simp [product,PDF.tensor]
  have y := w 0 _ ((ratio_square h g d).mixed h)
  simpa only [ratio_integral f g hs d,Trace.productPair,zero_time] using y

theorem zero_terminal (h : k ≤ N) (c : Continuous φ) (bp : 0 < B) (bd : ∀ x, |φ x| ≤ B)
    (dual : IsDual γ T (observable k c bp bd) W) :
    zeroth f k B W N T = (∫ x, φ x ∂(f T).prob)^k := by
  let g : Factors N := fun _ => f T
  rw [zero_eq g,Trace.finite_end f (dual N).2,empty_cumulant,observable,dite_eq_left h,
    test_expect,terminal_expect (ν := law k (f T).prob) h
      (fun e => mp_block (f T).prob e.injective) c bd]
  rw [mul_div_cancel₀ _ (by positivity : 2 * B^k ≠ 0),add_sub_cancel_right]
  unfold law iid
  rw [integral_fintype_prod_eq_pow φ,Fintype.card_fin]

end KacLandau.Hierarchy.Bridge
end
