import KacLandau.ParabolicSpaceEstimate

/-! # Cartesian form of the regularized angular diffusion -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace NNReal
namespace KacLandau.Parabolic.Interior
open Hierarchy.Bridge.Moll Barrier.Entropy.Root MaxwellMolecules

variable {n k : ℕ} {u v w g ψ : Config n → ℝ} {a b : Config n}

open Barrier
variable {γ ε : ℝ} {χ : ℝ → ℝ} {θ : Config n → ℝ}

def angularEntry (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Index n) (x : Config n) :=
  ∑ l : Label n, rate γ ε χ l x * coord i (firstV l x) * coord j (firstV l x)

def driftEntry (γ ε : ℝ) (χ : ℝ → ℝ) (i : Index n) (x : Config n) :=
  ∑ l : Label n, rate γ ε χ l x * coord i (secondV l x)

def matrix (γ ε : ℝ) (χ : ℝ → ℝ) (θ : Config n → ℝ) (i j : Index n) (x : Config n) :=
  (if i = j then ε else 0) + θ x * angularEntry γ ε χ i j x

theorem angularEntry_symmetric (γ ε : ℝ) (χ : ℝ → ℝ) (i j : Index n) (x : Config n) :
    angularEntry γ ε χ i j x = angularEntry γ ε χ j i x :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem angularEntry_pos (γ ε : ℝ) (c : ∀ r, 0 ≤ χ r) (x : Config n) (d : Index n → ℝ) :
    0 ≤ ∑ i, d i * ∑ j, angularEntry γ ε χ i j x * d j := by
  have e (i) : (∑ j, angularEntry γ ε χ i j x * d j) =
      ∑ l : Label n, rate γ ε χ l x * coord i (firstV l x) *
        ∑ j, coord j (firstV l x) * d j := by
    simp only [angularEntry,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  simp only [e,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun l _ => ?_
  have p : 0 ≤ rate γ ε χ l x := div_nonneg
    (mul_nonneg (c _) (Real.rpow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  have r := mul_nonneg p (sq_nonneg (∑ j, coord j (firstV l x) * d j))
  simp only [sq,Finset.sum_mul,Finset.mul_sum] at r
  refine r.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact Finset.sum_congr rfl fun j _ => by ring

theorem elliptic_matrix (γ ε : ℝ) (c : ∀ r, 0 ≤ χ r) (b : ∀ x, 0 ≤ θ x) :
    Elliptic ε (matrix γ ε χ θ) := by
  intro x d
  have v : (∑ i, d i * ∑ j, matrix γ ε χ θ i j x * d j) =
      ε * (∑ i, d i ^ 2) + θ x * (∑ i, d i * ∑ j, angularEntry γ ε χ i j x * d j) := by
    simp only [matrix,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,↓reduceIte,mul_add,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [v]
  exact le_add_of_nonneg_right (mul_nonneg (b x) (angularEntry_pos γ ε c x d))

def SmoothRate (γ ε : ℝ) (χ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ l : Label n, ContDiff ℝ ∞ (rate γ ε χ l)

theorem regularized_all (c : SmoothRate γ ε χ n) (d : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (regularized γ ε χ n ψ) := by
  have eq : regularized γ ε χ n ψ = fun x =>
      (∑ l, rate γ ε χ l x * angular l ψ x) + ε * laplacian ψ x := by
    ext x
    rw [regularized_angular _ _ _ (d.of_le (by norm_cast))]
    simp only [rate,div_mul_eq_mul_div,mul_assoc]
  rw [eq]
  have b := (d.fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl
  exact (ContDiff.sum fun l _ => (c l).mul (smooth_angular d l)).add
    (contDiff_const.mul (ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
      (b.clm_apply contDiff_const).clm_apply contDiff_const))

theorem smooth_core (c : SmoothRate γ ε χ n) : Core (regularized γ ε χ n) :=
  fun _ d k => ⟨regularized_all c d,regularized_compact _ _ _ (d.of_le (by simp)) k⟩

theorem entry_smooth (γ : ℝ) (c : SmoothRate γ ε χ n) (i : Index n) :
    ContDiff ℝ ∞ (driftEntry γ ε χ i) ∧ ∀ j, ContDiff ℝ ∞ (angularEntry γ ε χ i j) := by
  have u (l : Label n) : ContDiff ℝ ∞ (rel l) := by unfold rel; fun_prop
  have v (l : Label n) : ContDiff ℝ ∞ (firstV l) :=
    (kick _ _).contDiff.comp (((spinCLM l.2.2.1 l.2.2.2).contDiff.comp (u l)).const_smul (1/2:ℝ))
  have w (l : Label n) : ContDiff ℝ ∞ (secondV l) :=
    (kick _ _).contDiff.comp (((spinCLM l.2.2.1 l.2.2.2).contDiff.comp
      ((spinCLM l.2.2.1 l.2.2.2).contDiff.comp (u l))).const_smul (1/2:ℝ))
  exact ⟨ContDiff.sum fun l _ => (c l).mul ((coord i).contDiff.comp (w l)),
    fun j => ContDiff.sum fun l _ => ((c l).mul
      ((coord i).contDiff.comp (v l))).mul ((coord j).contDiff.comp (v l))⟩

theorem extend (d : CoreTest θ)
    {R : Index n → Index n → Config n → ℝ} (s : ∀ i j, ContDiff ℝ ∞ (R i j))
    (P : Index n → Index n → ℝ) {B : Index n → Index n → Config n → ℝ}
    (e : ∀ i j, B i j = fun x => P i j + θ x * R i j x) :
    (∀ i j, ContDiff ℝ ∞ (B i j)) ∧ ∃ C, ∀ i j, LipschitzWith C (B i j) := by
  refine ⟨fun i j => by rw [e]; exact contDiff_const.add (d.smooth.mul (s i j)),?_⟩
  have l (i j : Index n) : ∃ C, LipschitzWith C (B i j) := by
    have v : CoreTest (fun x => θ x * R i j x) := ⟨d.smooth.mul (s i j),d.compact.mul_right⟩
    obtain ⟨C,w⟩ := v.smooth.lipschitzWith_of_hasCompactSupport v.compact (by simp)
    rw [e]
    refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_add_left]
    exact w.dist_le_mul x y
  let K (p : Index n × Index n) := (l p.1 p.2).choose
  have b (i j : Index n) : (l i j).choose ≤ Finset.univ.sup K :=
    Finset.le_sup (f := K) (Finset.mem_univ (i,j))
  exact ⟨Finset.univ.sup K,fun i j => (l i j).choose_spec.weaken (b i j)⟩

theorem matrix_diffusion (γ : ℝ) (p : 0 < ε) (c : SmoothRate γ ε χ n) (nn : ∀ r, 0 ≤ χ r) (d : CoreTest θ) (b : ∀ x, 0 ≤ θ x) :
    Diffusion ε (matrix γ ε χ θ) := by
  have l := extend d (fun i => (entry_smooth γ c i).2)
    (fun i j => if i = j then ε else 0) (B := matrix γ ε χ θ) (fun _ _ => rfl)
  exact ⟨p,l.1,elliptic_matrix γ ε nn b,l.2⟩

end KacLandau.Parabolic.Interior
end
