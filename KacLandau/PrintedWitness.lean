import KacLandau.PrintedIncrease
import KacLandau.PrintedPhysical

/-! # A single input law and cutoff with strict finite growth in the printed family -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace KacLandau.Appendix.Printed

theorem Flow.normalized_increase {γ ε t : ℝ} {F : Path} {χ : ℝ → ℝ}
    (f : Flow γ ε χ F) (a : 0 < t) (l : rawFisher (F 0) < rawFisher (F t))
    (u : rawFisher (F t) < ⊤) :
    (f.pdf 0).jointFisher < (f.pdf t).jointFisher ∧ (f.pdf t).jointFisher < ⊤ := by
  rw [f.raw_eq_joint a.le] at l u
  rw [f.raw_eq_joint le_rfl] at l
  refine ⟨lt_of_not_ge (fun r => l.not_ge (mul_le_mul_right r _)),lt_top_iff_ne_top.mpr ?_⟩
  intro e
  rw [e,ENNReal.mul_top (ENNReal.ofReal_pos.mpr f.pos).ne'] at u
  exact lt_irrefl _ u

def Rises {χ : ℝ → ℝ} {ε : ℝ} {F : Path} (f : Flow (-3) ε χ F) : Prop :=
  (∀ t ≥ 0, ∀ x, 0 < F t x) ∧ ∃ t ∈ Ioo 0 ε,
    rawFisher (F 0) < rawFisher (F t) ∧ rawFisher (F t) < ⊤ ∧
    (f.pdf 0).jointFisher < (f.pdf t).jointFisher ∧ (f.pdf t).jointFisher < ⊤

/-- A common mollifier works for arbitrarily small target viscosities.
For each target, the law and the cutoff are fixed across the whole family. -/
theorem witness :
    ∃ (η : PDF Velocity) (k : Kernel η), ∀ δ > (0:ℝ),
      ∃ (P : PDF Velocity) (χ : ℝ → ℝ),
        ContDiff ℝ ∞ P.val ∧ HasCompactSupport P.val ∧ NormalEnergy P ∧
        (∫ v : Velocity, v ∂P.prob) = 0 ∧ Cut χ ∧
        ∃ ε ∈ Ioo (0:ℝ) δ, ∀ s : 0 < ε, ∀ {F : Path} (f : Flow (-3) ε χ F),
          F 0 = prod (initial χ P k s) → Rises f := by
  obtain ⟨η,κ,A,c,d,k,v,w,r,h,_,a,u,core⟩ := exists_core
  let kernel : Kernel η := ⟨d,k,v,w⟩
  refine ⟨η,kernel,fun δ q => ?_⟩
  have small := Core.small_pow (Core.small_pow tendsto_id 12 (by decide)) 6 (by decide)
  obtain ⟨ρ,x,y,z⟩ := (core.and ((scaled_increase r h a u).and
    ((small.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds q)))).exists
  obtain ⟨p,g,P,s,j,l,m,n,B,eq,trace⟩ := x
  obtain ⟨b,inc⟩ := y
  obtain ⟨G,U,V,t,t0,t1,i⟩ := inc B trace
  refine ⟨P,step (ρ^12),j,l,m,n,step_cut b,(ρ^12)^6,⟨s,z⟩,?_⟩
  intro e F f init
  obtain ⟨pos,τ,⟨τ0,τ1⟩,rise,fin⟩ := physical_increase b s eq U V f init t0 i
  exact ⟨pos,τ,⟨τ0,τ1.trans t1⟩,rise,fin,f.normalized_increase τ0 rise fin⟩

open MaxwellMolecules

def integrandI (F : Plane → ℝ) (x : Plane) :=
  ∑ i : Index 2, (fderiv ℝ F x (unit i))^2 / F x

theorem raw_integral {F : Plane → ℝ} (d : ContDiff ℝ 1 F)
    (b : ∀ x, 0 < F x) (l : rawFisher F < ⊤) :
    Integrable (integrandI F) ∧ (rawFisher F).toReal = ∫ x, integrandI F x := by
  have v : Continuous (integrandI F) := continuous_finsetSum _ fun i _ =>
    (((d.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2).div
      d.continuous (fun x => (b x).ne')
  have n : 0 ≤ᵐ[volume] integrandI F :=
    ae_of_all _ fun x => Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (b x).le)
  exact ⟨⟨v.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal n).mpr l⟩,
    (integral_eq_lintegral_of_nonneg_ae n v.aestronglyMeasurable).symm⟩

theorem Rises.integrals {χ : ℝ → ℝ} {ε : ℝ} {F : Path} {f : Flow (-3) ε χ F}
    (h : Rises f) :
    ¬ AntitoneOn (fun t => rawFisher (F t)) (Icc 0 ε) ∧
    ¬ AntitoneOn (fun t => (f.pdf t).jointFisher) (Icc 0 ε) ∧
    ∃ t ∈ Ioo 0 ε, Integrable (integrandI (F 0)) ∧ Integrable (integrandI (F t)) ∧
      (∫ x, integrandI (F 0) x) < ∫ x, integrandI (F t) x := by
  obtain ⟨pos,t,j,r,u,l,_⟩ := h
  have a := left_mem_Icc.mpr (j.1.trans j.2).le
  have b : t ∈ Icc 0 ε := ⟨j.1.le,j.2.le⟩
  obtain ⟨m,w⟩ := raw_integral ((f.smooth _ le_rfl).of_le (by simp))
    (pos _ le_rfl) (r.trans u)
  obtain ⟨n,y⟩ := raw_integral ((f.smooth _ j.1.le).of_le (by simp)) (pos _ j.1.le) u
  refine ⟨fun e => r.not_ge (e a b j.1.le),fun e => l.not_ge (e a b j.1.le),t,j,m,n,?_⟩
  rw [← w,← y]
  exact (ENNReal.toReal_lt_toReal (r.trans u).ne u.ne).mpr r

end KacLandau.Appendix.Printed
end
