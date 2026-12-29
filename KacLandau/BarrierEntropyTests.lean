import KacLandau.BarrierEntropyGradient

/-!
# Compact test fields for the variational entropy production

At level k, each component of the field avoids the collision diagonal
of its own label by radius (k+1)⁻¹. The fields are simple in time.
For each fixed level every sufficiently small viscosity has the original
coefficient on the field support, including the derivative support.
-/

noncomputable section
open Set MeasureTheory Filter Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy

variable {n k : ℕ} {γ T : ℝ} {χ : ℝ → ℝ}

structure Field (n k : ℕ) where
  val : Label n → Config n → ℝ
  smooth : ∀ l, ContDiff ℝ 1 (val l)
  compact : ∀ l, HasCompactSupport (val l)
  away : ∀ l x, x ∈ tsupport (val l) → radius k ≤ ‖rel l x‖

def fullRate (γ : ℝ) (l : Label n) (x : Config n) := ‖rel l x‖ ^ γ / n

def Field.cost (u : Field n k) (γ : ℝ) (x : Config n) :=
  ∑ l, potential l (fullRate γ l) (u.val l) x

theorem Field.agree (u : Field n k) (γ : ℝ) (cut : Truncation χ) {m : ℕ}
    (hm : radius m < radius k / 2) (l : Label n) :
    potential l (fullRate γ l) (u.val l) =
      potential l (rate γ (radius m) χ l) (u.val l) := by
  funext x
  by_cases hx : x ∈ tsupport (u.val l)
  · have e := (le_div_iff₀ (radius_pos m)).mpr
      (show 2 * radius m ≤ ‖rel l x‖ by linarith [u.away l x hx])
    rw [potential,potential,rate,cut.far _ e,one_mul,fullRate]
  rw [potential_zero l hx,potential_zero l hx]

def production (γ ε : ℝ) (χ : ℝ → ℝ) (g : PDF (Config n)) :=
  ∑ l : Label n, ∫ x, square l (rate γ ε χ l) g.val x

structure Regular (γ ε : ℝ) (χ : ℝ → ℝ) (g : PDF (Config n)) : Prop where
  smooth : ContDiff ℝ 1 g.val
  pos : ∀ x, 0 < g x
  finite : ∀ l, Integrable (square l (rate γ ε χ l) g.val)

structure Cut (χ : ℝ → ℝ) : Prop extends Truncation χ where
  cont : Continuous χ
  near : ∀ r ≤ 1, 0 ≤ r → χ r = 0

theorem Field.cont (u : Field n k) (γ : ℝ) (c : Cut χ) : Continuous (u.cost γ) := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  refine continuous_finsetSum _ fun l _ => ?_
  rw [u.agree γ c.toTruncation hm l]
  exact potential_cont l (rate_cont γ (radius_pos m) c.cont c.near l) (u.smooth l)

theorem Field.int (u : Field n k) (γ : ℝ) (c : Cut χ) : Integrable (u.cost γ) := by
  obtain ⟨m,hm⟩ := (radius_lim.eventually (gt_mem_nhds (half_pos (radius_pos k)))).exists
  refine integrable_finsetSum _ fun l _ => ?_
  rw [u.agree γ c.toTruncation hm l]
  exact (potential_cont l (rate_cont γ (radius_pos m) c.cont c.near l)
    (u.smooth l)).integrable_of_hasCompactSupport (potential_compact l (u.compact l))

theorem Field.le (u : Field n k) (c : Cut χ) {m : ℕ}
    (hm : radius m < radius k / 2) {g : PDF (Config n)} (h : Regular γ (radius m) χ g) :
    (∫ x, u.cost γ x ∂g.prob) ≤ production γ (radius m) χ g := by
  have b (l : Label n) : Integrable (fun x => potential l (fullRate γ l) (u.val l) x * g x) := by
    rw [u.agree γ c.toTruncation hm l]
    exact ((potential_cont l (rate_cont γ (radius_pos m) c.cont c.near l)
      (u.smooth l)).mul h.smooth.continuous).integrable_of_hasCompactSupport
        (potential_compact l (u.compact l)).mul_right
  rw [g.expect]
  simp only [cost,mul_comm (g.val _),sum_mul]
  rw [integral_finsetSum _ (fun l _ => b l)]
  refine sum_le_sum fun l _ => ?_
  rw [u.agree γ c.toTruncation hm l]
  exact dual_bound l (rate_cont γ (radius_pos m) c.cont c.near l)
    (fun s x => by simp [rate]) (fun x => div_nonneg
      (mul_nonneg (c.unit _).1 (Real.rpow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _))
    (u.smooth l) (u.compact l) h.smooth h.pos (h.finite l)

/-- Finite measurable partitions of time with independent spatial fields. -/
inductive Step (γ : ℝ) (k : ℕ) : (ℝ → Config n → ℝ) → Prop
  | zero : Step γ k (fun _ _ => 0)
  | fixed (u : Field n k) : Step γ k (fun _ => u.cost γ)
  | split {a b : ℝ → Config n → ℝ} (s : Set ℝ) [DecidablePred (· ∈ s)]
      (hs : MeasurableSet s) (ha : Step γ k a) (hb : Step γ k b) :
      Step γ k (s.piecewise a b)

variable {u : ℝ → Config n → ℝ}

theorem Step.increase (h : Step γ k u) {j : ℕ} (e : k ≤ j) : Step γ j u := by
  induction h with
  | zero => exact .zero
  | fixed a =>
    have r : radius j ≤ radius k :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right e 1)
    exact .fixed ⟨a.val,a.smooth,a.compact,fun l x hx => r.trans (a.away l x hx)⟩
  | split s hs _ _ p q => exact .split s hs p q

theorem Step.le (h : Step γ k u) (c : Cut χ) {m : ℕ}
    (hm : radius m < radius k / 2) {g : PDF (Config n)} (a : Regular γ (radius m) χ g) (t : ℝ) :
    (∫ x, u t x ∂g.prob) ≤ production γ (radius m) χ g := by
  induction h with
  | zero =>
    rw [integral_zero]
    exact sum_nonneg fun l _ => integral_nonneg fun x => div_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (c.unit _).1 (Real.rpow_nonneg (norm_nonneg _) _))
      (Nat.cast_nonneg _)) (sq_nonneg _)) (a.pos _).le
  | fixed v => exact v.le c hm a
  | split s hs _ _ p q =>
    by_cases e : t ∈ s
    · rw [piecewise_eq_of_mem s _ _ e]; exact p
    rw [piecewise_eq_of_notMem s _ _ e]; exact q

def PairContinuous (T : ℝ) (G : ℝ → PDF (Config n)) : Prop :=
  ∀ φ : Config n → ℝ, Integrable φ → ContinuousOn (fun t => ∫ x, φ x ∂(G t).prob) (Icc 0 T)

def value (G : ℝ → PDF (Config n)) (u : ℝ → Config n → ℝ) (t : ℝ) :=
  ∫ x, u t x ∂(G t).prob

theorem Step.integrable (h : Step γ k u) (c : Cut χ) {G : ℝ → PDF (Config n)}
    (p : PairContinuous T G) : IntegrableOn (value G u) (Icc 0 T) := by
  induction h with
  | zero => exact (p (fun _ => 0) (by simp)).integrableOn_Icc
  | fixed a => exact (p _ (a.int γ c)).integrableOn_Icc
  | split s hs _ _ a b =>
    refine (Integrable.piecewise hs a.integrable.integrableOn b.integrable.integrableOn).congr ?_
    refine ae_of_all _ fun t => ?_
    by_cases e : t ∈ s <;> simp [e,value]

theorem Step.uniform (h : Step γ k u) (c : Cut χ) {G : ℝ → PDF (Config n)}
    {F : ℕ → ℝ → PDF (Config n)}
    (p : ∀ φ : Config n → ℝ, Integrable φ →
      TendstoUniformlyOn (fun m t => ∫ x, φ x ∂(F m t).prob)
        (fun t => ∫ x, φ x ∂(G t).prob) subnet (Icc 0 T)) :
    TendstoUniformlyOn (fun m => value (F m) u) (value G u) subnet (Icc 0 T) := by
  induction h with
  | zero =>
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    exact Eventually.of_forall fun _ _ _ => by simpa [value]
  | fixed a => exact p _ (a.int γ c)
  | split s hs _ _ a b =>
    rw [Metric.tendstoUniformlyOn_iff] at a b ⊢
    intro ε he
    filter_upwards [a ε he,b ε he] with m am bm
    intro t ht
    by_cases e : t ∈ s
    · simpa only [value,piecewise_eq_of_mem s _ _ e] using am t ht
    simpa only [value,piecewise_eq_of_notMem s _ _ e] using bm t ht

end KacLandau.Barrier.Entropy
end
