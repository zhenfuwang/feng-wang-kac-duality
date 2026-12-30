import KacLandau.AppendixNextPositive

/-! # Localizing simple-in-time entropy test fields -/

noncomputable section
open MeasureTheory Filter Set Real ContinuousLinearMap
open scoped Topology Convolution
namespace KacLandau.Barrier.Entropy.Root.Uniqueness

variable {n : ℕ} {f g w χ : Config n → ℝ} (l : Label n) (m : ℕ)

open Barrier.Entropy
variable {M γ T δ a : ℝ} {u : ℝ → Config n → ℝ} {W : Label n → Config n → ℝ}
variable {k : ℕ}


variable {C K : ℝ} {U : ℝ → Config n → ℝ}

def force (χ f z : Config n → ℝ) := ∫ x, χ x ^ 2 * f x * z x
def add (δ : ℝ) (f : Config n → ℝ) (x : Config n) := f x + δ

theorem selected (b : Step γ k U) (s : ℝ) : ∃ z : Field n k, U s = z.cost γ := by
  induction b with
  | zero =>
    refine ⟨⟨fun _ _ => 0,fun _ => contDiff_const,fun _ => HasCompactSupport.zero,?_⟩,?_⟩
    · simp
    ext x
    simp [Field.cost,potential,tangent]
  | fixed z => exact ⟨z,rfl⟩
  | split s' _ _ _ v w => by_cases d : s ∈ s' <;> simp [d,v,w]

theorem Field_compact (z : Field n k) (γ : ℝ) : HasCompactSupport (z.cost γ) := by
  unfold Field.cost
  refine HasCompactSupport.intro (isCompact_iUnion (fun j => (z.compact j).isCompact))
    (fun x hx => Finset.sum_eq_zero fun j _ => ?_)
  exact potential_zero j (fun h => hx (mem_iUnion.mpr ⟨j,h⟩))

theorem step_bound (b : Step γ k U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, lOne (U t) ≤ B ∧ ∀ x, |U t x| ≤ B := by
  induction b with
  | zero => exact ⟨0,le_rfl,by simp [lOne]⟩
  | fixed z =>
    obtain ⟨B,d⟩ := (Field_compact z γ).exists_bound_of_continuous (z.cont γ Appendix.cut)
    exact ⟨max (lOne (z.cost γ)) B,(lOne_nn _).trans (le_max_left _ _),
      fun _ => ⟨le_max_left _ _,fun x => (show |z.cost γ x| ≤ B by simpa using d x).trans
        (le_max_right _ _)⟩⟩
  | split s _ _ _ v w =>
    obtain ⟨A,a,d⟩ := v
    obtain ⟨B,_,e⟩ := w
    refine ⟨max A B,a.trans (le_max_left _ _),fun t => ?_⟩
    by_cases h : t ∈ s
    · rw [piecewise_eq_of_mem s _ _ h]
      exact ⟨(d t).1.trans (le_max_left _ _),fun x => ((d t).2 x).trans (le_max_left _ _)⟩
    rw [piecewise_eq_of_notMem s _ _ h]
    exact ⟨(e t).1.trans (le_max_right _ _),fun x => ((e t).2 x).trans (le_max_right _ _)⟩

theorem force_time (h : Positive γ M T u) (c : Continuous χ)
    (t : HasCompactSupport χ) (b : Step γ k U) (δ : ℝ) :
    IntegrableOn (fun s => force χ (add δ (u s)) (U s)) (Icc 0 T) := by
  induction b with
  | zero => simp [force]
  | fixed z =>
    have q : Integrable (fun x => χ x ^ 2 * z.cost γ x) :=
      ((c.pow 2).mul (z.cont γ Appendix.cut)).integrable_of_hasCompactSupport
        (sq_compact t).mul_right
    have e (s) : force χ (add δ (u s)) (z.cost γ) =
        (∫ x, u s x * (χ x ^ 2 * z.cost γ x)) + ∫ x, δ * (χ x ^ 2 * z.cost γ x) := by
      obtain ⟨B,r⟩ := (sq_compact t).mul_right.exists_bound_of_continuous
        ((c.pow 2).mul (z.cont γ Appendix.cut))
      have i : Integrable (fun x => u s x * (χ x ^ 2 * z.cost γ x)) :=
        (h.int s).mul_bdd ((c.pow 2).mul (z.cont γ Appendix.cut)).aestronglyMeasurable
          (ae_of_all _ r)
      rw [← integral_add i (q.const_mul δ)]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp [add]; ring)
    simp_rw [e]
    exact ((h.cont _ q).add continuousOn_const).integrableOn_Icc
  | split s hs _ _ a b =>
    refine (Integrable.piecewise hs a.integrable.integrableOn b.integrable.integrableOn).congr ?_
    exact ae_of_all _ fun t => by by_cases e : t ∈ s <;> simp [e]

theorem force_err (h : Positive γ M T u) (c : Continuous χ) (t : HasCompactSupport χ)
    (e : ∀ x, |χ x| ≤ 1) (δ : ℝ) {z : Config n → ℝ} (d : Continuous z)
    {B : ℝ} (b : ∀ x, |z x| ≤ B) (s : ℝ) :
    force χ (add δ (u s)) z - force χ (reg m δ (u s)) z ≤
      B * lOne (mollify m (u s) - u s) := by
  have i {g : Config n → ℝ} (j : Integrable g) :
      Integrable (fun x => χ x ^ 2 * add δ g x * z x) := by
    obtain ⟨L,r⟩ := (sq_compact t).exists_bound_of_continuous (c.pow 2)
    have o : Integrable (fun x => χ x ^ 2 * add δ g x) := by
      simp only [add,mul_add]
      exact (moll_mul_int j (c.pow 2) (sq_compact t)).add
        (((c.pow 2).integrable_of_hasCompactSupport (sq_compact t)).mul_const _)
    exact o.mul_bdd d.aestronglyMeasurable (ae_of_all _ fun x => by simpa using b x)
  change force χ (add δ (u s)) z - force χ (add δ (mollify m (u s))) z ≤ _
  unfold force lOne
  rw [← integral_sub (i (h.int s)) (i (int m (h.int s))),← integral_const_mul]
  refine integral_mono ((i (h.int s)).sub (i (int m (h.int s))))
    (((int m (h.int s)).sub (h.int s)).abs.const_mul _) (fun x => ?_)
  dsimp only [Pi.sub_apply,add]
  rw [← sub_mul,← mul_sub,add_sub_add_right_eq_sub,mul_comm _ (z x)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_sub_comm]
  have p := (abs_nonneg _).trans (b x)
  exact mul_le_mul (b x) (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (e x))) (by positivity) p


theorem force_eq {z : Field n k} (h : ∀ j, Patch j χ (W j)) (c : Continuous χ)
    (t : HasCompactSupport χ)
    (r : ∀ x ∈ tsupport χ, ∀ j, W j x = rate γ j x) (d : Continuous f) :
    force χ f (z.cost γ) = ∑ j, ∫ x, priceH j χ f (W j) (z.val j) x := by
  have i (j) : Integrable (priceH j χ f (W j) (z.val j)) :=
    (((c.pow 2).mul d).mul (potential_cont j (h j).diff.continuous
      (z.smooth j))).integrable_of_hasCompactSupport (sq_compact t).mul_right.mul_right
  rw [← integral_finsetSum _ (fun j _ => i j)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Field.cost,priceH,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases v : x ∈ tsupport χ
  · by_cases e : j.1 = j.2.1
    · have a : x ∉ tsupport (z.val j) := by
        intro hx
        have b := z.away j x hx
        simp only [rel,e,sub_self,norm_zero] at b
        exact (radius_pos k).not_ge b
      rw [potential_zero j a,potential_zero j a]
    simp only [potential,r x v j,rate,ite_eq_right e]
  simp [image_eq_zero_of_notMem_tsupport v]

theorem l1_bound (i : Integrable f) (b : lOne f ≤ 2) :
    lOne (mollify m f - f) ≤ 4 := by
  have e := integral_mono ((int m i).sub i).abs ((int m i).abs.add i.abs)
    (fun x => abs_sub (mollify m f x) (f x))
  rw [integral_add' (int m i).abs i.abs] at e
  exact e.trans (show lOne (mollify m f) + lOne f ≤ 4 by linarith [contract m i])

def delta (m : ℕ) (a δ C : ℝ) (χ : Config n → ℝ) (W : Label n → Config n → ℝ)
    (u U : ℝ → Config n → ℝ) (s : ℝ) := max 0
      ((∑ j, ∫ x, fluxH j m δ χ (W j) (u s) x) + a * force χ (add δ (u s)) (U s) -
        C * ∑ j, ∫ x, price j χ (W j) x)

theorem delta_int (h : Positive γ M T u) (v : Constants M δ a C K)
    (b : ∀ j, Patch j χ (W j)) (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (q : Step γ k U) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IntegrableOn (delta m a δ C χ W u U) (Ioc 0 s) := by
    have i := ((continuousOn_finsetSum Finset.univ (fun l _ =>
      fluxH_time l m h v (b l) c t)).integrableOn_Icc (μ := volume)).add
      ((force_time h c.continuous t q δ).const_mul a)
    exact (integrable_const _).sup ((i.mono_set (show Ioc 0 s ⊆ Icc 0 T from
      fun _ hy => ⟨hy.1.le,hy.2.trans hs.2⟩)).sub (integrable_const _))

theorem delta_limit (h : Positive γ M T u) (v : Constants M δ a C K)
    (b : ∀ j, Patch j χ (W j)) (c : ContDiff ℝ 1 χ) (t : HasCompactSupport χ)
    (e : ∀ x, |χ x| ≤ 1) (r : ∀ x ∈ tsupport χ, ∀ j, W j x = rate γ j x)
    (q : Step γ k U) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Tendsto (fun m => ∫ y in Ioc 0 s, delta m a δ C χ W u U y) atTop (𝓝 0) := by
  choose A p d using fun j => entropy_flux j (b j) c t v h.pos
  choose B z j using fun l => cost l (b l).diff (b l).compact c.continuous t
  obtain ⟨L,o,w⟩ := step_bound q
  have x0 := v.l
  have bound (m) (y) (hy : y ∈ Icc 0 T) :
      delta m a δ C χ W u U y ≤ (∑ l, A l * lOne (err l m χ (W l) (u y))) +
        a * (L * lOne (mollify m (u y) - u y)) := by
    obtain ⟨g,eg⟩ := selected q y
    have d' := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
      d l m (h.int y) (h.posVal y) (h.cap y hy) (g.smooth l))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← force_eq b c.continuous t r (reg_diff m δ (h.int y)).continuous] at d'
    have e' := force_err m h c.continuous t e δ (g.cont γ Appendix.cut)
      (show ∀ x, |g.cost γ x| ≤ L by rw [← eg]; exact (w y).2) y
    rw [delta,eg]
    refine max_le (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (p l) (lOne_nn _))
      (mul_nonneg x0 (mul_nonneg o (lOne_nn _)))) ?_
    unfold fluxH
    linarith [mul_le_mul_of_nonneg_left e' x0]
  have mem : ∀ᵐ y ∂volume.restrict (Ioc 0 s), y ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => ⟨hy.1.le,hy.2.trans hs.2⟩
  have im (m) := delta_int m h v b c t q hs
  have dom : IntegrableOn (fun _ => (∑ l, A l * (B l * 2)) + a * (L * 4)) (Ioc 0 s) :=
    integrable_const _
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioc 0 s)) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun m => (im m).1) dom
      (fun m => mem.mono (fun y hy => ?_)) (mem.mono fun y hy => ?_)
  · rw [Real.norm_of_nonneg (show 0 ≤ delta m a δ C χ W u U y from le_max_left _ _)]
    refine (bound m y hy).trans (add_le_add (Finset.sum_le_sum fun l _ => ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (((j l m (h.int y)).1).trans
        (mul_le_mul_of_nonneg_left (h.mass y) (z l).le)) (p l)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (l1_bound m (h.int y) (h.mass y)) o) x0
  · have g := (tendsto_finsetSum Finset.univ fun l _ =>
        (commutator l (b l).diff (b l).compact (b l).inv c.continuous t (h.int y)).const_mul
          (A l)).add (((strong (h.int y)).const_mul L).const_mul a)
    simp only [mul_zero,Finset.sum_const_zero,add_zero] at g
    exact squeeze_zero (fun _ => le_max_left _ _) (fun m => bound m y hy) g

end KacLandau.Barrier.Entropy.Root.Uniqueness
end
