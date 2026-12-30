import KacLandau.HierarchyDirectEquation

/-! # Permutation invariance of the extracted weighted weak limit -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Convolution
namespace KacLandau.Hierarchy.Exchange.Identify
open Bridge Compactness Duality
variable {n k : ℕ} {γ T M A B : ℝ} {f : Curve} {a : ScalarField} {v : Levels}
    {W : ∀ N, ℝ → Test (Config N)} {w : ∀ N, Test (Config N)} {σ : ℕ → ℕ}

theorem invariant_limit {F : ℝ × Config n → ℝ} {U : ℕ → ℝ × Config n → ℝ}
    (h : L2Limit (times T) volume U F) (i : MemLp F 2 ((times T).prod volume))
    (ρ : Perm n) (s : ∀ j t x, U j (t,x ∘ ρ) = U j (t,x)) :
    ∀ᵐ t ∂times T, ∀ᵐ x, F (t,x ∘ ρ) = F (t,x) := by
  have q : MeasurePreserving (fun x : Config n => x ∘ ρ) volume volume := by
    rw [volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Velocity)) ρ).symm
  let D := fun x : Config n => x ∘ ρ
  have b : MeasurableEmbedding D :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Velocity) ρ).symm.measurableEmbedding
  have mp := (MeasurePreserving.id (times T)).prod q
  let H := fun z : ℝ × Config n => F (z.1,D z.2)
  have l : MemLp H 2 ((times T).prod volume) := i.comp_measurePreserving mp
  have e (j t) : pairAt volume (U j) H t = pairAt volume (U j) F t := by
    refine Eq.trans ?_ (q.integral_comp b (fun x => U j (t,x) * F (t,x)))
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [s,H,D])
  have j := h H l
  simp only [e] at j
  have y := tendsto_nhds_unique j (h F i)
  let μ := (times T).prod (volume : Measure (Config n))
  have g : (∫ z, F z * H z ∂μ) = ∫ z, F z * F z ∂μ := by
    rw [integral_prod (fun z => F z * H z) (i.integrable_mul l),
      integral_prod (fun z => F z * F z) (i.integrable_mul i)]
    exact y
  have z : (∫ z, (H z - F z)^2 ∂μ) = 0 := by
    have c : (∫ z, H z ^ 2 ∂μ) = ∫ z, F z ^ 2 ∂μ := mp_int mp i.integrable_sq
    simp only [sq] at c
    simp only [sub_sq,mul_assoc, mul_comm (H _) (F _)]
    have r : Integrable (fun z => 2 * (F z * H z)) μ := (i.integrable_mul l).const_mul 2
    have d : Integrable (fun z => H z ^ 2 - 2*(F z * H z)) μ := l.integrable_sq.sub r
    rw [integral_add d i.integrable_sq,
      integral_sub l.integrable_sq r,integral_const_mul]
    simp only [μ] at c g ⊢
    simp only [sq,g,c]
    ring
  have o := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (l.sub i).integrable_sq).mp z
  have a : H =ᵐ[μ] F := o.mono fun x e => sub_eq_zero.mp (show H x - F x = 0 from sq_eq_zero_iff.mp e)
  exact Measure.ae_ae_of_ae_prod a

theorem reorder {w : Config n → ℝ} (d : Rows.SymmetricSlice w)
    (ρ : Perm n) (x : Config n) : w (x ∘ ρ) = w x := by
  induction ρ using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul τ i j _ ih => exact (ih (x ∘ Equiv.swap i j)).trans (d.swap i j _)

theorem symmetric (p : Positive f a) (bp : 0 < B) (y : IsDual γ T w W)
    (d : TestsLimit f T (physical k B W) σ v)
    (cap : ∀ n, Cap (times T) volume (lift f (v n)) A) (n : ℕ) :
    ∀ᵐ t ∂times T, ∀ ρ : Perm n, (v n t ∘ fun x => x ∘ ρ) =ᵐ[law n (f t).prob] v n t := by
  rw [ae_all_iff]
  intro ρ
  have e (N t) := Rows.projected_slice (f t).prob (g := signed k B (W N t))
    ((measurable_const.mul (W N t).meas).sub measurable_const) (physical_bound k bp _)
    (fun τ x => by unfold signed; rw [(y N).1]) n
  have t (s : ℝ) (x : Config n) : (f s).tensor n (x ∘ ρ) = (f s).tensor n x := by
    simp only [PDF.tensor_apply]
    exact Equiv.prod_comp ρ (fun i => f s (x i))
  have z := invariant_limit (lifted_tests p.toRegular d n) (cap n).l2 ρ
    (fun j s x => by simp only [lift,t,Compactness.scaled,physical,reorder (e (σ j) s) ρ])
  rw [times,← Measure.restrict_congr_set Ioc_ae_eq_Icc] at z ⊢
  filter_upwards [z,ae_restrict_mem measurableSet_Ioc] with s h hs
  rw [← PDF.prob_tensor]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [h] with x hx
  simp only [lift,t] at hx
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (p.tensor hs.1 x)).ne' hx

open Trace

/-- Restore the full time interval by multiplying the local representative by η. -/
theorem cut_ramps {δ T : ℝ} {η ξ y Z : ℝ → ℝ} (e : WeakTrace δ T y Z)
    (hη : AbsolutelyContinuousOnInterval η 0 T)
    (hξ : ∀ᵐ t ∂times T, HasDerivAt η (ξ t) t)
    (o : ∀ t ≤ δ, η t = 0 ∧ ξ t = 0) :
    Trace.Ramps T (fun t => η t * y t) (fun t => η t * Z t + ξ t * y t) 0 := by
  let F := fun t => η t * version T 0 Z t
  have a : AbsolutelyContinuousOnInterval F 0 T := hη.mul (version_ac 0 e.rate)
  have p := (e.positive.trans e.lt).le
  have s : ∀ᵐ t ∂times T, F t = η t * y t ∧ deriv F t = η t * Z t + ξ t * y t := by
    have c := (ae_restrict_iff' measurableSet_Icc).mp e.representative
    filter_upwards [hξ,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae c,
      ae_restrict_of_ae (version_deriv 0 e.rate)] with t ht it yt dt
    have q : t ∈ uIcc 0 T := by rwa [uIcc_of_le p]
    have h : deriv F t = ξ t * version T 0 Z t + η t * Z t := (ht.mul (dt q)).deriv
    rw [h]
    rcases le_total t δ with lt|lt
    · simp [F,(o t lt).1,(o t lt).2]
    simp [F,yt ⟨lt,it.2⟩,add_comm]
  refine Physical.ramps_congr (y := F) (z := deriv F) ?_ (s.mono fun _ h => h.1)
    (s.mono fun _ h => h.2)
  intro u hu
  have sub : uIcc u T ⊆ uIcc 0 T := uIcc_subset_uIcc
    (by rw [uIcc_of_le p]; exact Ioo_subset_Icc_self hu) (by simp)
  have d : AbsolutelyContinuousOnInterval (fun t => t-u) u T :=
    (contDiffOn_id.sub contDiffOn_const).absolutelyContinuousOnInterval
  have j := d.integral_mul_deriv_eq_deriv_mul (a.mono sub)
  have z : deriv (fun t => t-u) = fun _ => 1 :=
    funext fun t => ((hasDerivAt_id' t).sub_const u).deriv
  have l : F T = 0 := by simp [F]
  simp only [l,sub_self,zero_mul,z,one_mul,mul_zero] at j ⊢
  linarith only [j]

end KacLandau.Hierarchy.Exchange.Identify
