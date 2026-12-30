import KacLandau.ParabolicExistence

/-!
# A double-time bound and the exact master identity

Pass the discrete identity ‖P^k f‖² = ⟪f,P^(2k) f⟫ to a weak limit.
Uniqueness for the master equation then gives equality, by restarting
the trajectory at the intermediate time.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff
namespace KacLandau.Parabolic

variable {E : Type*} [MeasureSpace E] {S : Scheme E} {P : PDF E} {M : ℝ}
  (a : Scheme.Start P M) (h : S.Reversible)

variable {a h} {F : ℝ → PDF E} {t : ℝ}

theorem two_index (g : Grid) (m : ℕ) (s : ℝ) :
    index g m (2*s) = g.count m s + g.count m s := by
  simp only [index,Grid.count,double,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [two_mul]

theorem state_square (m k : ℕ) :
    ‖state a h m k‖ ^ 2 = M^2 * pair a.test.val (S.atStep m (k+k) a.test) := by
  rw [← real_inner_self_eq_norm_sq,state_pair,h.dual a.int]
  simp only [Scheme.atStep,Function.iterate_add_apply]

def overlap (P Q : PDF E) := ∫ y, P y * Q y

theorem double_bound (d : S.Dense) (l : ∀ s, Scheme.Limit a h s (F s)) (p : 0 ≤ t) :
    overlap (F t) (F t) ≤ overlap (F (2*t)) P := by
  have lim : Tendsto (fun m => ‖state a h m (S.count m t)‖ ^ 2) subnet
      (𝓝 (overlap (F (2*t)) P)) := by
    have k := (even_sample d a.int a.test (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p)).const_mul
      (M^2)
    simp_rw [state_square,two_index] at *
    suffices overlap (F (2*t)) P = M^2 * S.value a.test.val a.test (2*t) by rwa [this]
    have y := (l (2*t)).dual a.test
    have z : S.value P.val a.test (2*t) = M * S.value a.test.val a.test (2*t) := by
      refine tendsto_nhds_unique (S.limit P.int _ _) (((S.limit a.int _ _).const_mul M).congr
        fun m => ?_)
      rw [pair,pair,← integral_const_mul]
      exact integral_congr_ae (a.eq.mono fun x hx => by dsimp only; rw [hx,mul_assoc])
    rw [z,(F _).expect] at y
    rw [sq,mul_assoc,y,← integral_const_mul,overlap]
    exact integral_congr_ae (a.eq.mono fun x hx => by dsimp only; rw [hx]; ring)
  have j := ((F t).in_l2 (ae_of_all _ (l t).cap)).1
  let v := j.toLp (F t).val
  have z : overlap (F t) (F t) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (l2_prod j j).symm
  have c : Tendsto (fun m => ⟪state a h m (S.count m t),v⟫) subnet
      (𝓝 (overlap (F t) (F t))) := by
    simp only [state,v,l2_prod]
    exact (l t).l2 _ j
  have e := le_of_tendsto_of_tendsto' (c.const_mul 2) (lim.add_const (‖v‖^2))
    (fun m => by
      have w := sq_nonneg ‖state a h m (S.count m t) - v‖
      rw [norm_sub_sq_real] at w
      linarith only [w])
  linarith


variable {n : ℕ} {γ : ℝ} {Q : PDF (Config n)} {G : ℝ → PDF (Config n)}

theorem restart {L : Generator (Config n)} (b : ∀ T, BoundedWeak L T Q G)
    (p : 0 ≤ t) (T : ℝ) : BoundedWeak L T (G t) (fun s => G (s+t)) := by
  obtain ⟨D,k⟩ := (b (T+t)).bounded
  have y : MapsTo (fun s => s+t) (Icc 0 T) (Icc 0 (T+t)) :=
    fun s hs => ⟨add_nonneg hs.1 p,add_le_add_left hs.2 _⟩
  refine ⟨by simp,⟨D,fun _ hs => k _ (y hs)⟩,fun φ d r => ?_⟩
  obtain ⟨u,w⟩ := (b (T+t)).equation φ d r
  refine ⟨u.comp (continuous_id.add continuous_const).continuousOn y,fun s hs => ?_⟩
  obtain ⟨i,z⟩ := w (s+t) ⟨add_pos_of_pos_of_nonneg hs.1 p,add_lt_add_left hs.2 _⟩
  exact ⟨i,by simpa only [Function.comp_def,mul_one] using z.comp s ((hasDerivAt_id' s).add_const t)⟩

theorem master_square (lo : -3 ≤ γ) (hi : γ ≤ 1)
    {u : Scheme.Start Q M} (l : ∀ s, Scheme.Limit u (collision_reversible γ n) s (G s))
    (p : 0 ≤ t) : overlap (G t) (G t) = overlap (G (2*t)) Q := by
  obtain ⟨a⟩ := Scheme.Start.exists_of_cap (P := G t) u.pos (ae_of_all _ (l t).cap)
  have h := collision_reversible γ n
  have q := collision_conservative γ n
  choose U r using a.exists_limit h (shells n) (fun j i => q _ (shell_radial n i) j)
  have d := master_consistent lo hi n
  have j (W : ℝ → PDF (Config n)) := integrated_iff (P := G t) (F := W) (show 0 < t+1 by linarith) (fun φ v k => (d φ v k).int')
  have e := ((j _).mpr (d.weak r)).same_density
    ((j _).mpr (restart (fun _ => d.weak l) p _)) lo hi (by linarith)
    (t := t) ⟨p,(lt_add_one _).le⟩
  have z := (l t).forward (G t).int
  rw [(G t).expect,(r t).dual,(U t).expect,← integral_const_mul] at z
  rw [two_mul,overlap,z,overlap]
  exact integral_congr_ae ((e.and u.eq).mono fun x hx => by dsimp only; rw [hx.1,hx.2]; ring)

end KacLandau.Parabolic
end
