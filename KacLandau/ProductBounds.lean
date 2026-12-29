import KacLandau.Differentials
import KacLandau.Decay
import KacLandau.Master

/-! # Decay through two derivatives of a tensor density -/

noncomputable section
open Finset MeasureTheory
open scoped ContDiff
namespace KacLandau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure JetBound (f : E → ℝ) (x : E) (C : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  val : |f x| ≤ C
  first : ∀ u, |dir u f x| ≤ C * ‖u‖
  second : ∀ u v, |dd u v f x| ≤ C * ‖u‖ * ‖v‖

namespace JetBound
variable {f g : E → ℝ} {x : E} {A B : ℝ}

theorem nn (a : JetBound f x A) : 0 ≤ A := (abs_nonneg _).trans a.val

theorem le (a : JetBound f x A) (h : A ≤ B) : JetBound f x B :=
  ⟨a.smooth,a.val.trans h,fun u => (a.first u).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun u v => (a.second u v).trans (by gcongr)⟩

theorem norm₁ (a : JetBound f x A) : ‖fderiv ℝ f x‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ a.nn fun u => (Real.norm_eq_abs _).le.trans (a.first u)

theorem norm₂ (a : JetBound f x A) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound₂ _ a.nn fun u v =>
    (Real.norm_eq_abs _).le.trans (a.second u v)

theorem of_norm (d : ContDiff ℝ 2 f) (h : ‖f x‖ ≤ A)
    (a : ‖fderiv ℝ f x‖ ≤ A) (b : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A) : JetBound f x A := by
  refine ⟨d,(Real.norm_eq_abs _).symm.le.trans h,fun u => ?_,fun u v => ?_⟩
  · exact (Real.norm_eq_abs _).symm.le.trans (((fderiv ℝ f x).le_opNorm u).trans (by gcongr))
  · exact (Real.norm_eq_abs _).symm.le.trans
      (((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ u v).trans (by gcongr))

private theorem abs_mul_bound {p q a b : ℝ} (hp : |p| ≤ a) (hq : |q| ≤ b) :
    |p*q| ≤ a*b := (abs_mul _ _).le.trans
  (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp))

theorem mul (a : JetBound f x A) (b : JetBound g x B) :
    JetBound (fun y => f y * g y) x (4*A*B) := by
  have ha := a.nn
  have hb := b.nn
  refine ⟨a.smooth.mul b.smooth,(abs_mul_bound a.val b.val).trans ?_,fun u => ?_,fun u v => ?_⟩
  · linarith [mul_nonneg ha hb]
  · rw [dir_mul _ _ (a.smooth.differentiable (by decide)) (b.smooth.differentiable (by decide))]
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul_bound a.val (b.first u))
      (abs_mul_bound b.val (a.first u))).trans ?_)
    linarith [show 0 ≤ A * B * ‖u‖ by positivity]
  · rw [dd_mul _ _ _ a.smooth b.smooth]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_mul_bound a.val (b.second u v))
        (abs_mul_bound (b.first v) (a.first u))))
      ((abs_add_le _ _).trans (add_le_add (abs_mul_bound b.val (a.second u v))
        (abs_mul_bound (a.first v) (b.first u))))).trans_eq (by ring))

theorem one (x : E) : JetBound (fun _ => 1) x 1 :=
  by
    refine ⟨contDiff_const,by simp,?_,?_⟩
    · intro u; simp [dir]
    · intro u v
      rw [← dir_dir u v x contDiff_const,
        show dir v (fun _ => 1) = (fun _ => 0) from funext fun _ => by simp [dir]]
      simp [dir]; positivity

theorem prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {W : ι → ℝ}
    (b : ∀ i, JetBound (f i) x (W i)) :
    JetBound (fun y => ∏ i ∈ s, f i y) x (∏ i ∈ s, 4 * W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one x
  | @insert i s hi ih =>
    simp only [prod_insert hi]; exact (b i).mul ih

theorem proj {f : Velocity → ℝ} {n : ℕ} {x : Config n} (i : Fin n)
    (b : JetBound f (x i) A) : JetBound (fun y : Config n => f (y i)) x A := by
  let L : Config n →L[ℝ] Velocity := ContinuousLinearMap.proj i
  have d := contDiff_apply ℝ Velocity (n := 2) i
  have e (y : Config n) : HasFDerivAt (fun z : Config n => z i) L y := hasFDerivAt_apply _ _
  have h := b.nn
  refine ⟨b.smooth.comp d,b.val,fun u => ?_,fun u v => ?_⟩
  · rw [dir_comp u x L e (b.smooth.differentiable (by decide))]
    exact (b.first _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) h)
  · rw [dd_comp u v x L e d b.smooth]
    exact (b.second _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) h)
      (norm_le_pi_norm v i) (norm_nonneg _) (by positivity))

end JetBound

theorem sum_kinetic_prod {n : ℕ} (x : Config n) (s : Finset (Fin n)) :
    1 + ∑ i ∈ s, kinetic (x i) ≤ ∏ i ∈ s, size (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have b : 0 ≤ ∑ j ∈ s, kinetic (x j) := sum_nonneg fun _ _ => kinetic_nn _
    have z := mul_le_mul_of_nonneg_left ih (size_pos (x i)).le
    unfold size at *
    nlinarith [mul_nonneg b (kinetic_nn (x i))]

structure Profile (f : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  rap : Rapid f
  rap₁ : Rapid (fderiv ℝ f)
  rap₂ : Rapid (fderiv ℝ (fderiv ℝ f))

namespace Profile

variable {f : Velocity → ℝ} {P : PDF Velocity}

theorem jetBound (p : Profile f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, JetBound f x (C / size x ^ k) := by
  obtain ⟨A,hA,a⟩ := p.rap.bound k
  obtain ⟨B,hB,b⟩ := p.rap₁.bound k
  obtain ⟨D,hD,d⟩ := p.rap₂.bound k
  refine ⟨A+B+D,by positivity,fun y => JetBound.of_norm p.smooth ?_ ?_ ?_⟩
  · exact (a y).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (size_pos _).le k))
  · exact (b y).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (size_pos _).le k))
  · exact (d y).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg (size_pos _).le k))

theorem tensor_bound (p : Profile P.val) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, JetBound (P.tensor n).val x (C / scale x ^ k) := by
  obtain ⟨A,h,b⟩ := p.jetBound k
  refine ⟨(4*A)^n,by positivity,fun x => ?_⟩
  have j := JetBound.prod (x := x) (f := fun i y => P (y i))
    (W := fun i => A / size (x i) ^ k) univ fun i => JetBound.proj i (b _)
  refine j.le ?_
  simp only [← mul_div_assoc,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (scale_pos _) _)
    (pow_le_pow_left₀ (scale_pos _).le (sum_kinetic_prod x univ) _)

theorem tensor_smooth (p : Profile P.val) (n : ℕ) : ContDiff ℝ 2 (P.tensor n).val := by
  obtain ⟨_,_,b⟩ := p.tensor_bound n 0
  exact (b 0).smooth

theorem tensor_orbit (p : Profile P.val) {n : ℕ} (l : Label n) : OrbitBound l (P.tensor n).val := by
  obtain ⟨C,h,b⟩ := p.tensor_bound n (order n)
  refine ⟨C,h,fun x => ⟨_,_,chain_twice l _ x (p.tensor_smooth n),fun s => ?_⟩⟩
  simpa only [orbit,scale,scale_hit_energy,norm_rel_hit] using
    curvature_bound l (P.tensor n).val (hit l s x) (b _).norm₁ (b _).norm₂

theorem tensor_valid (p : Profile P.val) {γ : ℝ} (a : -3 ≤ γ) (b : γ ≤ 1) (n : ℕ) :
    (collisions γ n).Valid (P.tensor n).val (landauMaster γ n (P.tensor n).val) := by
  rw [← master_eq γ (p.tensor_smooth n)]
  exact (domain_of_orbits a b (P.tensor n).int p.tensor_orbit).valid

end Profile

end KacLandau
end
