import KacLandau.EntropyWeakRiesz

/-! # Compact angular fields as vectors in the density-weighted L² space -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace
namespace KacLandau.Barrier.Entropy

variable {n k j : ℕ} {χ : ℝ → ℝ}

abbrev ScoreSpace (g : PDF (Config n)) := PiLp 2 (fun _ : Label n => Lp ℝ 2 g.prob)

namespace Field

def empty (n : ℕ) : Field n 0 :=
  ⟨fun _ => 0,fun _ => contDiff_const,fun _ => by unfold HasCompactSupport; simp,
    fun _ _ h => by simp at h⟩

private theorem anti_radius (h : k ≤ j) : radius j ≤ radius k :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

def join (u : Field n k) (v : Field n j) : Field n (max k j) where
  val l x := u.val l x + v.val l x
  smooth l := (u.smooth l).add (v.smooth l)
  compact l := (u.compact l).add (v.compact l)
  away l x h := by
    rcases tsupport_add _ _ h with a|a
    · exact (anti_radius (le_max_left _ _)).trans (u.away l x a)
    exact (anti_radius (le_max_right _ _)).trans (v.away l x a)

def scale (u : Field n k) (r : ℝ) : Field n k where
  val l x := r * u.val l x
  smooth l := contDiff_const.mul (u.smooth l)
  compact l := (u.compact l).mul_left
  away l x h := u.away l x (tsupport_mul_subset_right (f := fun _ => r) h)

def source (u : Field n k) (γ : ℝ) (l : Label n) (x : Config n) :=
  -(fullRate γ l x * tangent l (u.val l) x)

def test (u : Field n k) (γ : ℝ) (l : Label n) (x : Config n) :=
  √(fullRate γ l x) * u.val l x

variable (u : Field n k) (γ : ℝ) (c : Cut χ) (g : PDF (Config n))

include c in
theorem local_rate (l : Label n) :
    ∃ w : Config n → ℝ, Continuous w ∧ EqOn w (fullRate γ l) (tsupport (u.val l)) := by
  obtain ⟨m,r⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  refine ⟨rate γ (radius m) χ l,rate_cont γ (radius_pos m) c.cont c.near l,?_⟩
  intro x hx
  have h := (le_div_iff₀ (radius_pos m)).mpr
    (show 2 * radius m ≤ ‖rel l x‖ by linarith [u.away l x hx])
  rw [rate,c.far _ h,one_mul,fullRate]

include c in
theorem source_int (l : Label n) : Integrable (u.source γ l) g.prob := by
  obtain ⟨w,d,e⟩ := u.local_rate γ c l
  have a : u.source γ l = fun x => -(w x * tangent l (u.val l) x) := by
    funext x
    by_cases h : x ∈ tsupport (u.val l)
    · rw [source,e h]
    simp [source,tangent_zero l h]
  rw [a]
  obtain ⟨C,b⟩ := (show HasCompactSupport (fun x => w x * tangent l (u.val l) x)
    from (tangent_compact l (u.compact l)).mul_left).exists_bound_of_continuous
      (d.mul (tangent_cont l (u.smooth l)))
  exact ((integrable_const C).mono' (d.mul (tangent_cont l (u.smooth l))).aestronglyMeasurable
    (ae_of_all _ b)).neg

include c in
theorem test_mem (l : Label n) : MemLp (u.test γ l) 2 g.prob := by
  obtain ⟨w,d,e⟩ := u.local_rate γ c l
  have a : u.test γ l = fun x => √(w x) * u.val l x := by
    funext x
    by_cases h : x ∈ tsupport (u.val l)
    · rw [test,e h]
    simp [test,image_eq_zero_of_notMem_tsupport h]
  rw [a]
  have t := d.sqrt.mul (u.smooth l).continuous
  obtain ⟨C,b⟩ := (show HasCompactSupport (fun x => √(w x) * u.val l x)
    from (u.compact l).mul_left).exists_bound_of_continuous t
  exact MemLp.of_bound t.aestronglyMeasurable C (ae_of_all _ b)

def vector (u : Field n k) (γ : ℝ) (c : Cut χ) (g : PDF (Config n)) : ScoreSpace g :=
  WithLp.toLp 2 (fun l => (u.test_mem γ c g l).toLp _)

def linear (u : Field n k) (γ : ℝ) (g : PDF (Config n)) :=
  ∑ l, ∫ x, u.source γ l x ∂g.prob

theorem vector_norm (u : Field n k) (γ : ℝ) (c : Cut χ) (g : PDF (Config n)) :
    ‖u.vector γ c g‖^2 = ∑ l, ∫ x, (u.test γ l x)^2 ∂g.prob := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun l _ => ?_
  change ‖(u.test_mem γ c g l).toLp _‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae ((u.test_mem γ c g l).coeFn_toLp.mono fun x hx => by
    simp only [Real.inner_apply,hx,sq])

theorem cost_eq (u : Field n k) (γ : ℝ) (c : Cut χ) (g : PDF (Config n)) :
    (∫ x, u.cost γ x ∂g.prob) = 2 * u.linear γ g - ‖u.vector γ c g‖^2 := by
  have e (l : Label n) (x : Config n) : potential l (fullRate γ l) (u.val l) x =
      2 * u.source γ l x - (u.test γ l x)^2 := by
    rw [potential,source,test,mul_pow,Real.sq_sqrt (full_nn _ _ _)]
    ring
  simp only [cost,e,linear,vector_norm u γ c g]
  rw [integral_finsetSum _ (fun l _ => ((u.source_int γ c g l).const_mul 2).sub'
    (u.test_mem γ c g l).integrable_sq),Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    rw [integral_sub ((u.source_int γ c g l).const_mul 2) (u.test_mem γ c g l).integrable_sq,
      integral_const_mul]

end Field
end KacLandau.Barrier.Entropy
end
