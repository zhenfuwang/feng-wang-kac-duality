import KacLandau.HierarchyMollLocalize

/-! # Local renormalization without compact support of the solution

The spatial cutoff is one near the support of the test. All terms
introduced by the cutoff disappear. No Sobolev derivative, energy
estimate or time representative of the given field is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KacLandau.Hierarchy.Bridge.Moll

variable {n : ℕ} {ι : Type} [Fintype ι] {T κ : ℝ} {C : ℝ≥0}
    {u G g : ℝ → Config n → ℝ} {A H : ι → ι → ℝ → Config n → ℝ}
    {χ : Config n → ℝ} {e : ι → Config n} {B : ι → ℝ → Config n → ℝ}
    {W Q : ℝ × Config n → ℝ}

def active (W Q : ℝ × Config n → ℝ) (z : ℝ × Config n) :=
  z.2 ∈ tsupport (fun x => W (z.1,x)) ∨ Q z ≠ 0

theorem inactive {z : ℝ × Config n} (p : ¬ active W Q z) :
    W z = 0 ∧ Q z = 0 ∧ (∀ v, probeDir v W z = 0) ∧
      ∀ v w, dd v w (fun x => W (z.1,x)) z.2 = 0 := by
  have r := notMem_tsupport_iff_eventuallyEq.mp (not_or.mp p).1
  refine ⟨r.eq_of_nhds,not_not.mp (not_or.mp p).2,fun v => ?_,fun v w => ?_⟩
  · simp only [probeDir,dir,r.fderiv_eq (𝕜 := ℝ),fderiv_zero,Pi.zero_apply,
      _root_.zero_apply]
  simp only [dd,(r.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),fderiv_zero,Pi.zero_apply,
    _root_.zero_apply]

theorem cutoff_unit {x : Config n} (p : χ =ᶠ[𝓝 x] (fun _ => 1)) :
    χ x = 1 ∧ (∀ v, dir v χ x = 0) ∧ ∀ v w, dd v w χ x = 0 := by
  change χ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) at p
  refine ⟨p.eq_of_nhds,fun v => ?_,fun v w => ?_⟩
  · simp only [dir,p.fderiv_eq (𝕜 := ℝ),fderiv_const,Pi.zero_apply,_root_.zero_apply]
  simp only [dd,(p.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),fderiv_const,fderiv_zero,Pi.zero_apply,
    _root_.zero_apply]

theorem active_deriv {z : ℝ × Config n} {v : Config n}
    (p : W z ≠ 0 ∨ probeDir v W z ≠ 0) (Q : ℝ × Config n → ℝ) : active W Q z := by
  by_contra q
  exact p.elim (fun s => s (inactive q).1) (fun s => s ((inactive q).2.2.1 _))

theorem agree {z : ℝ × Config n} (p : χ =ᶠ[𝓝 z.2] (fun _ => 1))
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x) (e : ι → Config n) :
    (∀ i j, partialAt (e j) (H i j) z = partialAt (e j) (A i j) z) ∧
      ∀ W, hessTest e H W z = hessTest e A W z := by
  have eq (i j) : H i j z.1 =ᶠ[𝓝 z.2] A i j z.1 := by
    filter_upwards [p] with y hy
    exact extA i j _ y (hy.symm ▸ one_ne_zero)
  refine ⟨fun i j => ?_,fun W => ?_⟩
  · simp only [partialAt,dir,(eq i j).fderiv_eq (𝕜 := ℝ)]
  simp only [hessTest,(eq _ _).eq_of_nhds]

set_option maxHeartbeats 650000 in
theorem local_data
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x)
    (c : ∀ i j, Coefficient (e j) (H i j)) (b : ∀ i, Coefficient (e i) (B i))
    (r : Second e T W)
    (cover : ∀ᵐ z ∂space n T, active W Q z → χ =ᶠ[𝓝 z.2] (fun _ => 1))
    (drift : ∀ᵐ z ∂space n T, active W Q z → ∀ i,
      (∑ j, partialAt (e j) (A i j) z) = B i z.1 z.2)
    (src : ∀ᵐ z ∂space n T, W z ≠ 0 → G z.1 z.2 = g z.1 z.2 + divB e B z * u z.1 z.2)
    :
    (∀ᵐ z ∂space n T, OnProbe e H (cutFirst e A χ u) B (cutSource e A χ G u)
      (fun t x => χ x * u t x) (fun z => χ z.2 * g z.1 z.2) W z) ∧
    (∀ᵐ z ∂space n T, testDiv e H B W z = hessTest e A W z - W z * divB e B z) ∧
    (∀ᵐ z ∂space n T, χ z.2 * u z.1 z.2 = u z.1 z.2 ∨
      (W z = 0 ∧ testDiv e H B W z = Q z)) := by
  let L := fun z : ℝ × Config n => χ z.2 * g z.1 z.2
  have v : ∀ᵐ z ∂space n T, ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 →
      (∑ j, partialAt (e j) (H i j) z) = B i z.1 z.2 := by
    filter_upwards [cover,drift] with z hz dz
    intro i hi
    have y := active_deriv hi Q
    simp only [(agree (hz y) extA e).1,dz y]
  have f : ∀ᵐ z ∂space n T, ∀ i, W z ≠ 0 ∨ probeDir (e i) W z ≠ 0 →
      cutFirst e A χ u i z.1 z.2 = 0 := by
    filter_upwards [cover] with z hz
    intro i hi
    simp [cutFirst,edge,(cutoff_unit (hz (active_deriv hi Q))).2.1]
  have y : ∀ᵐ z ∂space n T, W z ≠ 0 → cutSource e A χ G u z.1 z.2 =
      L z + divB e B z * (χ z.2 * u z.1 z.2) := by
    filter_upwards [cover,src] with z hz sz
    intro nz
    have he := cutoff_unit (hz (.inl (subset_tsupport _ nz)))
    simp [L,cutSource,interior,he.1,he.2.2,sz nz]
  have eq : ∀ᵐ z ∂space n T, testDiv e H B W z = hessTest e A W z - W z * divB e B z := by
    filter_upwards [v,cover] with z vz hz
    rw [testDiv_expansion r c b z (fun i hi => vz i (.inr hi))]
    by_cases nz : active W Q z
    · rw [(agree (hz nz) extA e).2 W]
    obtain ⟨_,_,_,j'⟩ := inactive nz
    simp [hessTest,j']
  refine ⟨?_,eq,?_⟩
  · filter_upwards [v,f,y] with z vz fz yz
    exact onProbe_of_div z vz fz yz
  filter_upwards [cover,eq] with z hz ez
  by_cases nz : active W Q z
  · exact Or.inl (by rw [(cutoff_unit (hz nz)).1,one_mul])
  obtain ⟨s,t,_,j'⟩ := inactive nz
  exact Or.inr ⟨s,by simp [ez,hessTest,s,t,j']⟩

set_option maxHeartbeats 650000 in
theorem Equation.landau (q : Equation e T A 0 G u)
    (d : ContDiff ℝ 2 χ) (k : HasCompactSupport χ)
    (p : LocalField T u) (a : ∀ i j, LocalField T (fun t x => A i j t x * u t x))
    (j : LocalField T G) (l : LocalField T g) (tp : 0 < T) (kp : 0 < κ)
    (extA : ∀ i j t x, χ x ≠ 0 → H i j t x = A i j t x)
    (lip : ∀ᵐ t ∂times T, ∀ i j, LipschitzWith C (H i j t))
    (ell : ∀ᵐ t ∂times T, Elliptic κ (fun i j => H i j t))
    (c : ∀ i j, Coefficient (e j) (H i j)) (b : ∀ i, Coefficient (e i) (B i))
    (w : Probe e T W Q) (r : Second e T W)
    (cover : ∀ᵐ z ∂space n T, active W Q z → χ =ᶠ[𝓝 z.2] (fun _ => 1))
    (drift : ∀ᵐ z ∂space n T, active W Q z → ∀ i,
      (∑ j, partialAt (e j) (A i j) z) = B i z.1 z.2)
    (src : ∀ᵐ z ∂space n T, W z ≠ 0 → G z.1 z.2 = g z.1 z.2 + divB e B z * u z.1 z.2)
    (β : Truncation) (convex : ∀ x, 0 ≤ β.second x) (pos : ∀ᵐ z ∂space n T, 0 ≤ W z) :
    (∫ z, W z * β.first (u z.1 z.2) * g z.1 z.2 ∂space n T) ≤
      ∫ z, (hessTest e A W z - W z * divB e B z - Q z) * β.val (u z.1 z.2) ∂space n T := by
  have h := q.localize d k p a j tp kp extA lip ell
  let L := fun z : ℝ × Config n => χ z.2 * g z.1 z.2
  have m : MemLp L 2 (space n T) := (l.on_compact _ d.continuous k).lp
  obtain ⟨loc,eq,_⟩ := local_data extA c b r cover drift src
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ((h.renormalized_inequality c w b
    (w.test_flux r c b) m loc β convex pos).trans_eq (integral_congr_ae ?_))
  · filter_upwards [cover] with z hz
    by_cases nz : W z = 0
    · simp [nz]
    simp [L,(cutoff_unit (hz (.inl (subset_tsupport _ nz)))).1]
  filter_upwards [cover,eq] with z hz ez
  rw [ez]
  by_cases nz : active W Q z
  · simp only [(cutoff_unit (hz nz)).1,one_mul]
  obtain ⟨s,t,_,j'⟩ := inactive nz
  simp [hessTest,s,t,j']

/-- The compact-multiplier formulation follows from ordinary local L² on cylinders. -/
theorem LocalField.of_restrict (m : Measurable (Function.uncurry u))
    (s : ∀ t, LocallyIntegrable (u t) volume)
    (p : ∀ K : Set (Config n), IsCompact K →
      MemLp (Function.uncurry u) 2 ((space n T).restrict (Prod.snd ⁻¹' K))) :
    LocalField T u := by
  refine ⟨s,?_⟩
  intro ψ h k
  have l : Measurable (fun z : ℝ × Config n => ψ z.2) := h.measurable.comp measurable_snd
  refine ⟨l.mul m,?_,fun t => (s t).integrable_smul_left_of_hasCompactSupport h k⟩
  have y : IsCompact (tsupport ψ) := k
  have i := (memLp_indicator_iff_restrict
    (y.measurableSet.preimage (measurable_snd (α := ℝ)))).mpr (p _ y)
  obtain ⟨B,b⟩ := k.exists_bound_of_continuous h
  refine (Strong.bound_mul i l.aestronglyMeasurable
    (C := B) (fun z => b z.2)).ae_eq (ae_of_all _ fun z => ?_)
  by_cases hz : z.2 ∈ tsupport ψ
  · simp [hz,Function.uncurry]
  have e : ψ z.2 = 0 := notMem_tsupport_iff_eventuallyEq.mp hz |>.eq_of_nhds
  simp [e,Function.uncurry]

end KacLandau.Hierarchy.Bridge.Moll
end
