import KacLandau.ShellCut

/-! # Combining laws on disjoint energy regions with a smooth transition -/

noncomputable section
open MeasureTheory Set
namespace KacLandau

variable {n : ℕ} {P Q : PDF (Config n)} {k : ℕ}

def sameShell (k : ℕ) (P Q : PDF (Config n)) :=
  (∫ x, shellCut k x ∂P.prob) = ∫ x, shellCut k x ∂Q.prob

theorem shell_int (k : ℕ) (P : PDF (Config n)) : Integrable (shellCut k) P.prob :=
  (cb_of_compact (shellCut_smooth k) (shellCut_support k)).integrable P

def blendVal (k : ℕ) (P Q : PDF (Config n)) (x : Config n) :=
  P x + Q x * shellCut k x - P x * shellCut k x

theorem blend_nonneg (k : ℕ) (P Q : PDF (Config n)) (x : Config n) :
    0 ≤ blendVal k P Q x := by
  have v := mul_le_of_le_one_right (P.nonneg x) (shellCut_le k x)
  exact sub_nonneg.mpr (v.trans (le_add_of_nonneg_right (mul_nonneg (Q.nonneg x) (shellCut_nn k x))))

/-- Outside the time interval of the Cauchy problem the first law can
serve as an arbitrary extension if the shell masses fail to agree. -/
def blend (k : ℕ) (P Q : PDF (Config n)) : PDF (Config n) := by
  classical
  exact if h : sameShell k P Q then
    ⟨blendVal k P Q,
      (P.meas.add (Q.meas.mul (shellCut_smooth k).continuous.measurable)).sub
        (P.meas.mul (shellCut_smooth k).continuous.measurable),
      blend_nonneg k P Q,
      (P.int.add (Q.expect_int.mp (shell_int k Q))).sub (P.expect_int.mp (shell_int k P)),by
        have u := Q.expect_int.mp (shell_int k Q)
        have v := P.expect_int.mp (shell_int k P)
        unfold blendVal
        rw [integral_sub (P.int.fun_add u) v,integral_add P.int u,← Q.expect,← P.expect,P.mass,
          show (∫ x, shellCut k x ∂P.prob) = _ from h,add_sub_cancel_right]⟩
  else P

theorem sameShell.val (e : sameShell k P Q) (x : Config n) :
    blend k P Q x = P x + Q x * shellCut k x - P x * shellCut k x := by
  rw [blend,dite_eq_left e]
  rfl

theorem sameShell.initial (e : sameShell k P Q) (h : Q.prob = P.prob) :
    (blend k P Q).prob = P.prob := by
  apply withDensity_congr_ae
  filter_upwards [PDF.same h] with x hx
  rw [e.val,hx,add_sub_cancel_right]

theorem sameShell.cap (e : sameShell k P Q) {A B : ℝ} (p : ∀ᵐ x, P x ≤ A)
    (q : ∀ᵐ x, Q x ≤ B) : ∀ᵐ x, blend k P Q x ≤ A+B := by
  filter_upwards [p,q] with x hx hy
  rw [e.val]
  exact (sub_le_self _ (mul_nonneg (P.nonneg x) (shellCut_nn k x))).trans
    (add_le_add hx ((mul_le_of_le_one_right (Q.nonneg x) (shellCut_le k x)).trans hy))

theorem sameShell.expect (e : sameShell k P Q) {g : Config n → ℝ} (u : Integrable g P.prob)
    (p : Integrable (shellCut k * g) P.prob) (q : Integrable (shellCut k * g) Q.prob) :
    Integrable g (blend k P Q).prob ∧ (∫ x, g x ∂(blend k P Q).prob) =
      (∫ x, g x ∂P.prob) + (∫ x, (shellCut k * g : Config n → ℝ) x ∂Q.prob) -
        (∫ x, (shellCut k * g : Config n → ℝ) x ∂P.prob) := by
  have eq : (fun x => blend k P Q x * g x) = fun x =>
      P x * g x + Q x * (shellCut k * g : Config n → ℝ) x - P x * (shellCut k * g : Config n → ℝ) x := by
    funext x
    rw [e.val,Pi.mul_apply]
    ring
  have j := P.expect_int.mp u
  have a := P.expect_int.mp p
  have b := Q.expect_int.mp q
  rw [PDF.expect_int,PDF.expect,P.expect,Q.expect,P.expect,eq]
  exact ⟨(j.fun_add b).sub' a,by rw [integral_sub (j.fun_add b) a,integral_add j b]⟩

variable {F G : ℝ → PDF (Config n)} {γ T t : ℝ}

theorem IntegratedWeak.shell (h : IntegratedWeak (landauMaster γ n) T P F) (k : ℕ)
    (ht : t ∈ Icc 0 T) : sameShell k (F t) P := by
  have b := (h.equation _ (shellCut_smooth k) (shellCut_support k)).2 t ht
  simpa only [shellCut_generator,integral_zero,add_zero,sameShell] using b

theorem BoundedWeak.same (a : -3 ≤ γ) (b : γ ≤ 1) (p : 0 < T)
    (f : BoundedWeak (landauMaster γ n) T P F) (g : BoundedWeak (landauMaster γ n) T P G)
    (k : ℕ) (ht : t ∈ Icc 0 T) : sameShell k (F t) (G t) := by
  have i := fun (H : ℝ → PDF (Config n)) => (integrated_iff (P := P) (F := H) p
    (fun φ d c => (master_consistent a b n φ d c).int')).mpr
  exact Eq.trans ((i _ f).shell k ht) (Eq.symm ((i _ g).shell k ht))

theorem prob_eq_of_blends (h : ∀ k, sameShell k P Q)
    (e : ∀ k, (blend k P Q).prob = P.prob) : Q.prob = P.prob := by
  apply withDensity_congr_ae
  filter_upwards [ae_all_iff.mpr fun k => PDF.same (e k)] with x hx
  obtain ⟨k,hk⟩ := shellCut_one x
  have z := hx k
  rw [(h k).val,hk,mul_one,mul_one,add_sub_cancel_left] at z
  exact congrArg _ z

end KacLandau
end
