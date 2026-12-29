import KacLandau.HierarchyTests

/-!
# Weak finite hierarchy before grouping the collision pairs

The time derivative acts on the hidden particles only. Moving the
generator onto the mixed product avoids taking classical derivatives
of the backward observable. Every test is in the generator domain.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace KacLandau.Hierarchy
open Cluster

variable {N : ℕ} {f : Curve} {a : ScalarField} {t T γ : ℝ}
variable (g : Factors N) (s : Labels N)

theorem mixed_time (h : Regular f a) (ht : 0 < t) :
    Integrable (mixedDot g s (f t) (a t)) ∧
    L1DerivAt (fun r => (product (mix g s (f r))).val) (mixedDot g s (f t) (a t)) t := by
  let I := Set.Icc (t/2) (t+1)
  obtain ⟨A,hA,b⟩ := h.rap.dom ht
  obtain ⟨D,hD,d⟩ := h.dt.dom ht
  let K (i : Fin N) (v : Velocity) := g i v + (A+D) * decay v
  have ki (i) : Integrable (K i) := (g i).int.add (decay_int.const_mul _)
  have kn (i v) : 0 ≤ K i v := add_nonneg ((g i).nonneg v)
    (mul_nonneg (add_nonneg hA hD) (decay_pos v).le)
  let H (x : Config N) := (N : ℝ) * ∏ j, K j (x j)
  have hi : Integrable H :=
    (Integrable.fintype_prod (μ := fun _ => volume) (f := K) ki).const_mul _
  have bd (r : ℝ) (hr : r ∈ I) (x : Config N) :
      |mixedDot g s (f r) (a r) x| ≤ H x := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (∏ j, K j (x j)) ?_).trans_eq
      (by rw [card_univ,Fintype.card_fin,nsmul_eq_mul]))
    intro i hi'
    rw [abs_mul,abs_prod,← prod_erase_mul _ _ hi']
    refine mul_le_mul (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => ?_))
      ?_ (abs_nonneg _) (prod_nonneg fun _ _ => kn _ _)
    · rw [abs_of_nonneg ((mix g s (f r) j).nonneg _)]
      have l := decay_pos (x j)
      unfold mix K
      split
      · exact le_add_of_nonneg_right (by positivity)
      have q := b r hr (x j)
      rw [Real.norm_of_nonneg ((f r).nonneg _)] at q
      nlinarith [(g j).nonneg (x j)]
    · split
      · rw [abs_zero]; exact kn _ _
      have q := d r hr (x i)
      rw [Real.norm_eq_abs] at q
      unfold K
      nlinarith [(g i).nonneg (x i), decay_pos (x i)]
  have n : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have m : Measurable (mixedDot g s (f t) (a t)) := by
    refine measurable_fun_sum _ fun i _ => Measurable.mul
      (measurable_fun_prod _ fun j _ => (mix g s (f t) j).meas.comp (measurable_pi_apply j)) ?_
    by_cases w : i ∈ s
    · simp only [w, ↓reduceIte]; exact measurable_const
    simp only [w, ↓reduceIte]
    exact (h.dt.space t ht).measurable.comp (measurable_pi_apply i)
  have j : Integrable (mixedDot g s (f t) (a t)) := hi.mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (bd t (mem_of_mem_nhds n) x))
  refine ⟨j, lOne_deriv_of_bound (d := fun r => mixedDot g s (f r) (a r))
    (fun _ => (product _).int) j n (convex_Icc _ _) ?_ hi bd⟩
  intro r hr x
  refine HasDerivAt.fun_finsetProd (f := fun i u => mix g s (f u) i (x i))
    (f' := fun i => if i ∈ s then 0 else a r (x i)) (u := univ) fun i _ => ?_
  by_cases e : i ∈ s
  · simp only [mix, e, ↓reduceIte]; exact hasDerivAt_const _ _
  simp only [mix, e, ↓reduceIte]
  exact h.deriv r (by linarith [hr.1]) _

theorem product_smooth (p : ∀ i, Profile (g i).val) : ContDiff ℝ 2 (product g).val := by
  choose A _ b using fun i => (p i).jetBound 0
  exact (JetBound.prod (x := (0 : Config N)) (f := fun i y => g i (y i))
    (W := fun i => A i / size (0 : Velocity) ^ 0) univ
    fun i => JetBound.proj i (b i _)).smooth

def flux (γ : ℝ) (g : Factors N) (P : PDF Velocity) (a : Velocity → ℝ)
    (W : Test (Config N)) (s : Labels N) :=
  pair (mixedDot g s P a - landauMaster γ N (product (mix g s P)).val) W

variable {W : ℝ → Test (Config N)} {w : Test (Config N)}
    (p : ∀ i, Profile (g i).val) (h : Regular f a) (lo : -3 ≤ γ) (hi : γ ≤ 1)
    (r : Represents γ T w W) (ht : t ∈ Set.Ioo 0 T)
include p h lo hi r ht

/-- Lemma 4.1 at the first display of the proof, with the collision
derivatives on the test side. -/
theorem marginal_weak :
    HasDerivAt (fun u => ∫ x, marginal (f u).prob (W u).val s x ∂(product g).prob)
      (flux γ g (f t) (a t) (W t) s) t := by
  have m (i) : Profile (mix g s (f t) i).val := by
    unfold mix
    split
    · exact p i
    exact h.profile ht.1
  have v := (product_domain _ m lo hi).valid
  rw [master_eq γ (product_smooth _ m)] at v
  obtain ⟨i,d⟩ := mixed_time g s h ht.1
  have q := (master_consistent lo hi N).dense.backward_deriv w
    (fun u => (product (mix g s (f u))).int) ht.2 i d v
  simp only [marginal_test]
  rw [r t _ (i.sub v.int')] at q
  have e : (collisions γ N).backward T (fun u => (product (mix g s (f u))).val) w =
      fun u => pair (product (mix g s (f u))).val (W u) :=
    funext fun u => r u _ (product _).int
  rw [e] at q
  exact q

/-- The ungrouped form of Lemma 4.2 for the actual cluster projection. -/
theorem cumulant_weak :
    HasDerivAt (fun u => ∫ x, cumulant (f u).prob (W u).val s x ∂(product g).prob)
      (contrast (flux γ g (f t) (a t) (W t)) s) t := by
  have j (u : ℝ) (z : Labels N) :
      Integrable (marginal (f u).prob (W u).val z) (product g).prob := by
    refine (integrable_const (1:ℝ)).mono'
      (marginal_meas _ (W u).meas z).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact marginal_bound _ (W u).meas (fun x =>
      (Real.norm_eq_abs _).symm.le.trans ((W u).norm_le x)) z x
  simp only [cumulant, contrast, integral_finsetSum _ fun z _ => (j _ z).const_mul _,
    integral_const_mul]
  exact HasDerivAt.fun_sum fun z _ => (marginal_weak g z p h lo hi r ht).const_mul _

end KacLandau.Hierarchy
end
