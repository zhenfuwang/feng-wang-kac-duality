import KacLandau.EntropyRoot

/-!
# Compatibility of all angular derivatives at almost every configuration

A common sequence of smooth functions approximates all collision
directions pointwise almost everywhere after localization in energy.
In particular, the angular derivatives cannot be prescribed independently.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {D : Label n → Config n → ℝ}

theorem shell_weak (w : AngularRoot γ g D) (k : ℕ) (l : Label n) :
    WeakAngular l (fun x => shellCut k x * √(g x)) (fun x => shellCut k x * D l x) := by
  intro u d h
  have a := (shellCut_smooth k (n := n)).of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have b := w.weak l _ (a.mul d) h.mul_left
  simp only [tangent_invariant l a (fun s y => shellCut_hit k l y s) d] at b
  simpa only [mul_assoc,mul_left_comm,mul_comm] using b

theorem common_derivatives (w : AngularRoot γ g D) (k : ℕ) :
    ∃ F : ℕ → Config n → ℝ, (∀ m, ContDiff ℝ 1 (F m)) ∧
      ∀ᵐ x, ∀ l, Tendsto (fun m => tangent l (F m) x) atTop (𝓝 (shellCut k x * D l x)) := by
  let f (x : Config n) := shellCut k x * √(g x)
  let q (l : Label n) (x) := shellCut k x * D l x
  have c := (shellCut_smooth k (n := n)).continuous
  have a : MemLp (fun x => √(g x)) 2 := by
    rw [memLp_two_iff_integrable_sq g.meas.sqrt.aestronglyMeasurable]
    simpa only [sq_sqrt (g.nonneg _)] using! g.int
  have i : Integrable f := (c.memLp_of_hasCompactSupport (p := 2) (shellCut_support k)).integrable_mul a
  have j (l) : Integrable (q l) := (w.local_int l).integrable_smul_left_of_hasCompactSupport
    c (shellCut_support k)
  have b (r : ℕ) : ∃ m, ∀ l, lOne (mollify m (q l) - q l) ≤ (1/2)^r := by
    apply Eventually.exists (f := atTop)
    rw [eventually_all]
    exact fun l => (strong (j l)).eventually (ge_mem_nhds (by positivity))
  choose m e using b
  refine ⟨fun r => mollify (m r) f,fun r => smooth _ i,ae_all_iff.mpr fun l => ?_⟩
  obtain ⟨_,_,u⟩ := envelope (j l) (m := m) (fun r => e r l)
  exact u.mono fun x hx => hx.2.congr fun r => (commute l _ i (shell_weak w k l) x).symm

theorem compatible (w : AngularRoot γ g D) :
    ∀ᵐ x, ∃ F : ℕ → Config n → ℝ, (∀ m, ContDiff ℝ 1 (F m)) ∧
      ∀ l, Tendsto (fun m => tangent l (F m) x) atTop (𝓝 (D l x)) := by
  choose F h a using common_derivatives w
  filter_upwards [ae_all_iff.mpr a] with x hx
  obtain ⟨k,e⟩ := shellCut_one x
  exact ⟨F k,h k,fun l => by simpa only [e,one_mul] using hx k l⟩

theorem cyclic (w : AngularRoot γ g D) :
    ∀ᵐ x, ∀ i j a b c, (x i - x j) c * D (i,j,a,b) x =
      (x i - x j) a * D (i,j,c,b) x - (x i - x j) b * D (i,j,c,a) x := by
  filter_upwards [compatible w] with x hx
  obtain ⟨F,_,h⟩ := hx
  intro i j a b c
  refine tendsto_nhds_unique (((h (i,j,a,b)).const_mul ((x i-x j) c)).congr (fun m => ?_))
    (((h (i,j,c,b)).const_mul _).sub ((h (i,j,c,a)).const_mul _))
  simp only [tangent,firstV,rel,spin,map_smul,map_sub,smul_eq_mul]
  ring

end KacLandau.Barrier.Entropy.Root
end
