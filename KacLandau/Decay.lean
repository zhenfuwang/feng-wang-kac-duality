import KacLandau.LocalPower

/-! # Polynomial growth and rapid decay

All bounds are with respect to `size v = 1 + ‖v‖²`. These elementary versions
of Schwartz seminorms are used for derivatives and for products with the
coefficients of the equation.
-/

noncomputable section
open MeasureTheory Finset Real

namespace KacLandau

@[fun_prop] structure Growth {E : Type*} [NormedAddCommGroup E] (f : Velocity → E) : Prop where
  cont : Continuous f
  bound : ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * size x ^ k

@[fun_prop] structure Rapid {E : Type*} [NormedAddCommGroup E] (f : Velocity → E) : Prop where
  cont : Continuous f
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C / size x ^ k

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : Velocity → E} {u v : Velocity → ℝ}

theorem Growth.of_bound (c : Continuous f) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : Growth f :=
  ⟨c,0,C,(norm_nonneg _).trans (h 0),by simpa using h⟩

theorem Growth.major (b : Growth f) {h : Velocity → F}
    (c : Continuous h) (e : ∀ x, ‖h x‖ ≤ ‖f x‖) : Growth h := by
  obtain ⟨k,C,a,d⟩ := b.bound
  exact ⟨c,k,C,a,fun x => (e x).trans (d x)⟩

theorem Rapid.major (b : Rapid f) {h : Velocity → F}
    (c : Continuous h) (e : ∀ x, ‖h x‖ ≤ ‖f x‖) : Rapid h := by
  refine ⟨c,fun k => ?_⟩
  obtain ⟨C,a,d⟩ := b.bound k
  exact ⟨C,a,fun x => (e x).trans (d x)⟩

theorem Rapid.bounded (b : Rapid f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  simpa using b.bound 0

theorem Rapid.growth (b : Rapid f) : Growth f := by
  obtain ⟨C,_,h⟩ := b.bounded
  exact Growth.of_bound b.cont h

theorem Rapid.integrable (b : Rapid f) : Integrable f := by
  obtain ⟨C,_,h⟩ := b.bound 2
  refine (decay_int.const_mul C).mono' b.cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [decay,← mul_div_assoc,mul_one] using h x

theorem Rapid.le_decay (b : Rapid f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * decay x := by
  simpa only [decay,← mul_div_assoc,mul_one] using b.bound 2

@[fun_prop] theorem growth_const (v : E) : Growth (fun _ => v) :=
  Growth.of_bound continuous_const fun _ => le_rfl

@[fun_prop] theorem rapid_zero : Rapid (fun _ => (0:E)) :=
  ⟨continuous_const,fun k => ⟨0,le_rfl,by simp⟩⟩

@[fun_prop] theorem growth_size : Growth size := by
  refine ⟨size_cont,1,1,zero_le_one,fun x => ?_⟩
  rw [Real.norm_of_nonneg (size_pos x).le,pow_one,one_mul]

@[fun_prop] theorem growth_id : Growth (fun x : Velocity => x) :=
  growth_size.major continuous_id fun x => (norm_le_size x).trans (le_abs_self _)

@[fun_prop] theorem Growth.add (a : Growth f) (b : Growth g) :
    Growth (fun x => f x + g x) := by
  obtain ⟨k,A,ha,c⟩ := a.bound
  obtain ⟨l,B,hb,d⟩ := b.bound
  refine ⟨a.cont.add b.cont,max k l,A+B,add_nonneg ha hb,fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans <| add_le_add
    ((c x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (size_ge x) (le_max_left k l)) ha))
    ((d x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (size_ge x) (le_max_right k l)) hb))

@[fun_prop] theorem Rapid.add (a : Rapid f) (b : Rapid g) :
    Rapid (fun x => f x + g x) := by
  refine ⟨a.cont.add b.cont,fun k => ?_⟩
  obtain ⟨A,ha,c⟩ := a.bound k
  obtain ⟨B,hb,d⟩ := b.bound k
  exact ⟨A+B,add_nonneg ha hb,fun x => (norm_add_le _ _).trans <|
    (add_le_add (c x) (d x)).trans_eq (add_div _ _ _).symm⟩

@[fun_prop] theorem Growth.neg (a : Growth f) : Growth (fun x => -f x) :=
  a.major a.cont.neg (fun _ => (norm_neg _).le)

@[fun_prop] theorem Rapid.neg (a : Rapid f) : Rapid (fun x => -f x) :=
  a.major a.cont.neg (fun _ => (norm_neg _).le)

@[fun_prop] theorem Growth.sub (a : Growth f) (b : Growth g) : Growth (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

@[fun_prop] theorem Rapid.sub (a : Rapid f) (b : Rapid g) : Rapid (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

@[fun_prop] theorem Growth.norm (a : Growth f) : Growth (fun x => ‖f x‖) :=
  a.major a.cont.norm fun _ => (norm_norm _).le

@[fun_prop] theorem Rapid.norm (a : Rapid f) : Rapid (fun x => ‖f x‖) :=
  a.major a.cont.norm fun _ => (norm_norm _).le

@[fun_prop] theorem Growth.mul (a : Growth u) (b : Growth v) : Growth (fun x => u x * v x) := by
  obtain ⟨k,A,ha,c⟩ := a.bound
  obtain ⟨l,B,hb,d⟩ := b.bound
  refine ⟨a.cont.mul b.cont,k+l,A*B,mul_nonneg ha hb,fun x => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (c x) (d x) (norm_nonneg _) ((norm_nonneg _).trans (c x))

@[fun_prop] theorem Rapid.mul_growth (a : Rapid u) (b : Growth v) :
    Rapid (fun x => u x * v x) := by
  obtain ⟨l,B,hb,d⟩ := b.bound
  refine ⟨a.cont.mul b.cont,fun k => ?_⟩
  obtain ⟨A,ha,c⟩ := a.bound (k+l)
  refine ⟨A*B,mul_nonneg ha hb,fun x => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (c x) (d x) (norm_nonneg _) ((norm_nonneg _).trans (c x))).trans_eq ?_
  have h := (size_pos x).ne'
  rw [pow_add]
  field_simp

@[fun_prop] theorem Growth.mul_rapid (a : Growth u) (b : Rapid v) :
    Rapid (fun x => u x * v x) := by
  simpa only [mul_comm] using b.mul_growth a

@[fun_prop] theorem Rapid.mul (a : Rapid u) (b : Rapid v) : Rapid (fun x => u x * v x) :=
  a.mul_growth b.growth

@[fun_prop] theorem Growth.pow (a : Growth u) (k : ℕ) : Growth (fun x => u x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using growth_const (1:ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul a

theorem Rapid.pow (a : Rapid u) {k : ℕ} (hk : 0 < k) : Rapid (fun x => u x ^ k) := by
  cases k with
  | zero => exact (lt_irrefl 0 hk).elim
  | succ k => simpa only [pow_succ] using (a.growth.pow k).mul_rapid a

@[fun_prop] theorem Rapid.sq (a : Rapid u) : Rapid (fun x => u x ^ 2) :=
  a.pow (by decide)

@[fun_prop] theorem Growth.abs (a : Growth u) : Growth (fun x => |u x|) :=
  a.major a.cont.abs fun x => by simp

@[fun_prop] theorem Rapid.abs (a : Rapid u) : Rapid (fun x => |u x|) :=
  a.major a.cont.abs fun x => by simp

theorem Growth.inv {d : ℝ} (a : Growth u) (hd : 0 < d) (h : ∀ x, d ≤ u x) :
    Growth (fun x => (u x)⁻¹) := by
  have v x := hd.trans_le (h x)
  apply Growth.of_bound (a.cont.inv₀ (fun x => (v x).ne')) (C := d⁻¹)
  intro x
  rw [Pi.inv_apply,Real.norm_of_nonneg (inv_nonneg.mpr (v x).le)]
  simpa only [one_div] using one_div_le_one_div_of_le hd (h x)

@[fun_prop] theorem growth_size_pow (p : ℝ) : Growth (fun x => size x ^ p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  refine ⟨size_cont.rpow_const (fun x => Or.inl (size_pos x).ne'),
    n,1,zero_le_one,fun x => ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (size_pos _).le _),one_mul,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (size_ge x) hn.le

variable {ι : Type*} {h : ι → Velocity → E}

@[fun_prop] theorem rapid_sum (s : Finset ι) (b : ∀ i ∈ s, Rapid (h i)) :
    Rapid (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact rapid_zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (b i (mem_insert_self _ _)).add (ih fun j hj => b j (mem_insert_of_mem hj))

@[fun_prop] theorem growth_sum (s : Finset ι) (b : ∀ i ∈ s, Growth (h i)) :
    Growth (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact growth_const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (b i (mem_insert_self _ _)).add (ih fun j hj => b j (mem_insert_of_mem hj))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Velocity → E →L[ℝ] F}

theorem Rapid.apply (a : Rapid L) (v : E) : Rapid (fun x => L x v) := by
  refine ⟨a.cont.clm_apply continuous_const,fun k => ?_⟩
  obtain ⟨C,c,d⟩ := a.bound k
  refine ⟨C*‖v‖,mul_nonneg c (norm_nonneg _),fun x => ?_⟩
  exact ((L x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (d x)
    (norm_nonneg _)).trans_eq (div_mul_eq_mul_div _ _ _))

theorem Growth.apply (a : Growth L) (v : E) : Growth (fun x => L x v) := by
  obtain ⟨k,C,c,d⟩ := a.bound
  refine ⟨a.cont.clm_apply continuous_const,k,C*‖v‖,mul_nonneg c (norm_nonneg _),fun x => ?_⟩
  exact ((L x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (d x)
    (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))

end KacLandau
end
