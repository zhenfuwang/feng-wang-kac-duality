import KacLandau.HierarchyKernelProjection

/-!
# The signed differential contribution after removing the two kernel terms

No derivative of the limiting field is used. We integrate the sum of the
projected Dirichlet form and the signed discrepancy before passing to
the limit. The summands need not have separate limits.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KacLandau.Hierarchy.Bridge
open Compactness

variable {γ M A T : ℝ} {f : Curve} {a : ScalarField} {n : ℕ} {v : Levels}
variable {p : Positive f a} {D : System f T n} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n)
include e

omit e in
theorem kernel_integrable (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    {u : ℝ → Config n → ℝ} {d : ℝ → Config (n+2) → ℝ}
    (i : Rows.Joint u) (j : Rows.Joint d)
    (x : ∀ᵐ t ∂times T, MemLp (u t) 2 (law n (f t).prob))
    (y : ∀ᵐ t ∂times T, MemLp (d t) 2 (law (n+2) (f t).prob))
    (s : Cap (times T) volume (lift f u) A) (z : Cap (times T) volume (lift f d) A)
    (b c : ℝ) :
    IntegrableOn (kernelPart γ f a b c u d) (Ioc 0 T) := by
  obtain ⟨w,k⟩ := interaction_control h info mom tp
  refine (w.integrable.mul_const ((|b| + |c|) * A^2)).mono'
    (kernel_meas h mom i j b c) ?_
  have r := ((x.and y).and (s.bound.and z.bound))
  filter_upwards [k,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self r]
    with t kt e
  obtain ⟨⟨it,jt⟩,ut,dt⟩ := e
  rw [lift_mass] at ut dt
  rw [Real.norm_eq_abs]
  exact kernel_dom kt it jt ut dt b c

def Frame.differential {δ : ℝ} {m : ℕ} (F : Frame γ δ T f a v n m) (t : ℝ) :=
  gradientTerm γ (f t).prob (spatialGradient (F.proj t)) + F.discrepancy F.coeff t

def interactions (γ : ℝ) (f : Curve) (a : ScalarField)
    (n : ℕ) (u : ℝ → Config n → ℝ) (v : Levels) :=
  kernelPart γ f a n (√(((n:ℝ)+1)*(n+2))) u (v (n+2))

theorem Exhaustive.split_integral (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc (D.δ j) T) :
    IntegrableOn (D.frames l j).differential (Ioc t T) ∧
    (∫ s in Ioc t T, (D.frames l j).differential s) =
     -((D.frames l j).energy (D.frames l j).coeff t) / 2 -
      ∫ s in Ioc t T, interactions γ f a n (D.project l j) v s := by
  let F := D.frames l j
  have pr := F.projection p.toRegular (e.nonsingular l j)
  have z : IntegrableOn (interactions γ f a n (D.project l j) v) (Ioc t T) :=
    (kernel_integrable h info mom (F.positive.trans F.lt)
      (F.joint_proj p.toRegular pr) (m _) (ae_of_all _ F.lp_proj) (sp _)
      (F.cap_proj p.toRegular pr sp (cap _)) (cap _) _ _).mono_set
        (Ioc_subset_Ioc (F.positive.le.trans ht.1) le_rfl)
  obtain ⟨i,b⟩ := F.tail F.coeff p.toRegular pr ht
  have eq : F.differential =ᵐ[volume.restrict (Ioc t T)] fun s =>
      F.cost F.coeff s / 2 - interactions γ f a n (D.project l j) v s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have u : s ∈ Icc (D.δ j) T := ⟨ht.1.trans hs.1.le,hs.2⟩
    have a' : D.project l j s = F.proj s := indicator_of_mem u _
    unfold interactions kernelPart Frame.differential
    rw [F.cost_eq _ p.toRegular u,a']
    unfold production Frame.proj
    ring
  refine ⟨((i.integrable.div_const 2).sub z.integrable).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub (i.integrable.div_const 2) z.integrable,
    integral_div,b,neg_neg]

theorem Exhaustive.differential_limit (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (sp : Rows.Spatial f T v)
    (m : ∀ k, Rows.Joint (v k)) (cap : ∀ k, Cap (times T) volume (lift f (v k)) A) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => ∫ s in Ioc t T, (D.frames l j).differential s) atTop
        (𝓝 (-levelEnergy f v n t / 2 - ∫ s in Ioc t T, interactions γ f a n (v n) v s)) := by
  have pr (j) := (D.frames l j).projection p.toRegular (e.nonsingular l j)
  have eq := ae_all_iff.mpr fun j => (ae_restrict_iff' measurableSet_Icc).mp
    ((D.frames l j).pythagoras _ (pr j) sp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae eq,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self (e.dense l sp (cap _).slices)]
    with t ht q r
  have u : Tendsto (fun j => (D.frames l j).energy (D.frames l j).coeff t)
      atTop (𝓝 (levelEnergy f v n t)) := by
    have b := r.const_sub (levelEnergy f v n t)
    rw [sub_zero] at b
    apply b.congr'
    filter_upwards [D.starts.eventually (gt_mem_nhds ht.1)] with j hj
    exact (eq_sub_of_add_eq' (q j ⟨hj.le,ht.2⟩)).symm
  have y := (e.kernel_projection l h info mom sp m cap n
    (√(((n:ℝ)+1)*(n+2)))).2 t (Ioc_subset_Icc_self ht)
  apply ((u.neg.div_const 2).sub y).congr'
  filter_upwards [D.starts.eventually (gt_mem_nhds ht.1)] with j hj
  exact (e.split_integral l h info mom sp m cap j ⟨hj.le,ht.2⟩).2.symm

end KacLandau.Hierarchy.Bridge
end
