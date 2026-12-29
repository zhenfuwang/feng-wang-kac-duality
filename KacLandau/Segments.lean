import KacLandau.FullWeight

/-! # Differences estimated by averaging along a segment -/

noncomputable section
open MeasureTheory Set Finset
namespace KacLandau

theorem Slice.cap_all {γ M N : ℝ} {P : PDF Velocity} (s : Slice γ M N P)
    (h : Profile P.val) (x : Velocity) : P x ≤ M := by
  have e : P.val =ᵐ[volume] (fun y => min (P y) M) := s.cap.mono fun _ a => (min_eq_left a).symm
  exact (congrFun (Measure.eq_of_ae_eq e h.rap.cont (h.rap.cont.min continuous_const)) x).le.trans
    (min_le_right _ _)

def along (v w : Velocity) (t : ℝ) := t • (v-w) + w
def average (D : Velocity → ℝ) (v w : Velocity) := ∫ t in Ioc (0:ℝ) 1, D (along v w t)

theorem average_nn {D : Velocity → ℝ} (n : ∀ x, 0 ≤ D x) (v w) :
    0 ≤ average D v w := integral_nonneg fun _ => n _

theorem dir_sum_axes (f : Velocity → ℝ) (z x) : dir z f x = ∑ i, z i * dx i f x := by
  unfold dx dir
  refine (congrArg (fderiv ℝ f x) (basis_sum z).symm).trans ?_
  simp only [map_sum,map_smul,smul_eq_mul]

theorem ShortTest.dir_rap {f : Velocity → ℝ} (h : ShortTest f) (z) : Rapid (dir z f) := by
  rw [show dir z f = _ from funext (dir_sum_axes f z)]
  exact rapid_sum univ (h := fun i x => z i * dx i f x) fun i _ =>
    (growth_const _).mul_rapid (h.r₁ i)

@[fun_prop] theorem along_cont (v w : Velocity) : Continuous (along v w) := by
  unfold along; fun_prop

theorem ShortTest.segment {f : Velocity → ℝ} (h : ShortTest f) (v w : Velocity) :
    (∫ t in (0:ℝ)..1, dir (v-w) f (along v w t)) = f v - f w := by
  have d (t : ℝ) : HasDerivAt (along v w) (v-w) t := by
    unfold along
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (v-w)).add_const w
  have e (t) : HasDerivAt (f ∘ along v w) (dir (v-w) f (along v w t)) t :=
    (h.d (along v w t)).hasFDerivAt.comp_hasDerivAt t (d t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
    (((h.dir_rap _).cont.comp (along_cont v w)).intervalIntegrable _ _)]
  simp [along]

theorem average_eq (D v w) : average D v w = ∫ t in (0:ℝ)..1, D (along v w t) :=
  (intervalIntegral.integral_of_le zero_le_one).symm

theorem segment_integral {f g D : ℝ → ℝ} (a : Continuous f) (b : Continuous g)
    (c : Continuous D) {K : ℝ} (h : ∀ x y, |f x * g y| ≤ K * (D x + D y)) :
    |(∫ x in (0:ℝ)..1, f x) * (∫ x in (0:ℝ)..1, g x)| ≤ 2*K*(∫ x in (0:ℝ)..1, D x) := by
  let I := Ioc (0:ℝ) 1
  have e : volume.real I = 1 := by simp [I,Real.volume_real_Ioc]
  have k {u : ℝ → ℝ} (m : Continuous u) : IntegrableOn u I := m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have r (x : ℝ) : |f x * ∫ y in I, g y| ≤ K * (D x + ∫ y in I, D y) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono (((k b).const_mul _).abs)
        ((k (continuous_const.fun_add c)).const_mul K) (fun y => h x y)).trans_eq ?_)
    rw [integral_const_mul,integral_add (k continuous_const) (k c),setIntegral_const,e,one_smul]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (((k a).mul_const _).abs)
      ((k (c.fun_add continuous_const)).const_mul K) r).trans_eq ?_)
  rw [integral_const_mul,integral_add (k c) (k continuous_const),setIntegral_const,e,one_smul]
  ring

theorem segment_product {f g D : Velocity → ℝ} (a : ShortTest f) (b : ShortTest g)
    (d : Continuous D) (v w : Velocity) {K : ℝ}
    (h : ∀ x y, |dir (v-w) f x * dir (v-w) g y| ≤ K * (D x + D y)) :
    |(f v - f w) * (g v - g w)| ≤ 2*K*average D v w := by
  rw [← a.segment v w,← b.segment v w,average_eq]
  exact segment_integral ((a.dir_rap _).cont.comp (along_cont _ _))
    ((b.dir_rap _).cont.comp (along_cont _ _)) (d.comp (along_cont _ _))
    fun _ _ => h _ _

end KacLandau
end
