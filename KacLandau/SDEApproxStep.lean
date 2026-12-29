import KacLandau.SDEApproxUniform

/-!
# One random binary collision

Assign a disjoint interval to every ordered label and sign. A draw outside
the active intervals leaves the velocities unchanged. Integration over a
single standard normal gives exactly the reversible collision operator.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace KacLandau.SDE.Approx

abbrev Choice (n : ℕ) := Label n × Bool

variable {n : ℕ} (γ : ℝ) (m : ℕ)

def rank (r : Choice n) := (Fintype.equivFin (Choice n) r).val

def base (r : Choice n) := ((rank r : ℝ) + 1/2) * reserve n

def cell (r : Choice n) (x : Config n) :=
  draw ⁻¹' Ioc (base r) (base r + weight γ m r.1 x)

def next (m : ℕ) (r : Choice n) (x : Config n) :=
  hit r.1 (if r.2 then radius m else -radius m) x

def update (x : Config n) (z : ℝ) :=
  x + ∑ r : Choice n, (cell γ m r x).indicator (fun _ => next m r x - x) z

theorem cell_meas (r : Choice n) (x : Config n) : MeasurableSet (cell γ m r x) :=
  draw_cont.measurable measurableSet_Ioc

theorem cell_prob (r : Choice n) (x : Config n) :
    normal.real (cell γ m r x) = weight γ m r.1 x := by
  have h : (rank r : ℝ) < (Fintype.card (Label n) : ℝ) * 2 := by
    have g : rank r < Fintype.card (Choice n) := (Fintype.equivFin (Choice n) r).isLt
    rw [show Fintype.card (Choice n) = Fintype.card (Label n) * 2 by
      rw [Fintype.card_prod,Fintype.card_bool]] at g
    exact_mod_cast g
  have a : 0 < base r := mul_pos (by positivity) (reserve_pos _)
  have b : base r + weight γ m r.1 x < 1 := by
    refine (add_le_add le_rfl (weight_le _ _ _ _)).trans_lt ?_
    rw [base,reserve,mul_one_div,← add_div,div_lt_one (by positivity)]
    linarith
  rw [cell,draw_interval a b (le_add_of_nonneg_right (weight_nn _ _ _ _)),add_sub_cancel_left]

theorem unique_cell {r s : Choice n} {x : Config n} {z : ℝ}
    (a : z ∈ cell γ m r x) (b : z ∈ cell γ m s x) : r = s := by
  have bound (i j : Choice n) (l : rank i < rank j) :
      base i + weight γ m i.1 x ≤ base j := by
    refine (add_le_add le_rfl (weight_le _ _ _ _)).trans ?_
    have e : (rank i : ℝ) + 1 ≤ rank j := by exact_mod_cast l
    rw [base,base,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (reserve_pos _).le
  rcases lt_trichotomy (rank r) (rank s) with h|h|h
  · exact False.elim (b.1.not_ge (a.2.trans (bound _ _ h)))
  · exact (Fintype.equivFin (Choice n)).injective (Fin.ext h)
  · exact False.elim (a.1.not_ge (b.2.trans (bound _ _ h)))

theorem update_hit {x : Config n} {z : ℝ} {r : Choice n} (h : z ∈ cell γ m r x) :
    update γ m x z = next m r x := by
  rw [update,Finset.sum_eq_single r,Set.indicator_of_mem h,add_sub_cancel]
  · exact fun s _ d => Set.indicator_of_notMem (fun e => d (unique_cell γ m e h)) _
  · simp

theorem update_idle {x : Config n} {z : ℝ} (h : ∀ r, z ∉ cell γ m r x) :
    update γ m x z = x := by
  simp [update,h,Set.indicator_of_notMem]

theorem update_meas : Measurable (fun p : Config n × ℝ => update γ m p.1 p.2) := by
  apply measurable_fst.add
  refine Finset.measurable_fun_sum _ fun r _ => ?_
  have k : MeasurableSet {p : Config n × ℝ | p.2 ∈ cell γ m r p.1} :=
    (measurableSet_lt measurable_const (draw_cont.measurable.comp measurable_snd)).inter
      (measurableSet_le (draw_cont.measurable.comp measurable_snd)
        (measurable_const.add ((edge γ m r.1).meas.comp measurable_fst)))
  have b : Measurable (next m r) := measurable_collide _ _ _ _ _
  exact ((b.comp measurable_fst).sub measurable_fst).indicator k

theorem invariants (x : Config n) (z : ℝ) :
    momentum (update γ m x z) = momentum x ∧ energy (update γ m x z) = energy x := by
  by_cases h : ∃ r, z ∈ cell γ m r x
  · obtain ⟨r,h⟩ := h
    rw [update_hit γ m h]
    exact ⟨momentum_hit _ _ _,collide_energy _ _ _ _ _ _⟩
  · rw [update_idle γ m (not_exists.mp h)]
    exact ⟨rfl,rfl⟩

theorem update_expand (x : Config n) (z : ℝ) (w : Config n → ℝ) :
    w (update γ m x z) = w x +
      ∑ r : Choice n, (cell γ m r x).indicator (fun _ => w (next m r x) - w x) z := by
  by_cases h : ∃ r, z ∈ cell γ m r x
  · obtain ⟨r,h⟩ := h
    rw [update_hit γ m h,Finset.sum_eq_single r,Set.indicator_of_mem h,add_sub_cancel]
    · exact fun s _ d => Set.indicator_of_notMem (fun e => d (unique_cell γ m e h)) _
    · simp
  · have e := not_exists.mp h
    simp [update_idle γ m e,e,Set.indicator_of_notMem]

theorem transition (x : Config n) (w : Config n → ℝ) :
    (∫ z, w (update γ m x z) ∂normal) = (batch γ m n).apply w x := by
  let f (r : Choice n) := (cell γ m r x).indicator (fun _ => w (next m r x) - w x)
  have i (r) (_ : r ∈ Finset.univ) : Integrable (f r) normal :=
    (integrable_const _).indicator (cell_meas _ _ _ _)
  simp_rw [update_expand γ m x _ w]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ i),integral_const,
    probReal_univ,one_smul,integral_finsetSum _ i]
  change _ = (batch γ m n).apply w x
  simp only [f,integral_indicator_const _ (cell_meas γ m _ _),cell_prob,smul_eq_mul,
    Fintype.sum_prod_type,Fintype.sum_bool,Mix.apply]
  refine congrArg (w x + ·) (Finset.sum_congr rfl fun l _ => ?_)
  iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [next,batch,edge,Jump.delta,Bool.false_eq_true,↓reduceIte]
  ring

end KacLandau.SDE.Approx
end
