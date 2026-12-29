import KacLandau.SDEApproxStep

/-!
# Stochastic realizations on a common Wiener space

At each integer clock tick the walk reads one fresh increment. The
independence of that increment from the entire previous path follows
from the Brownian weak Markov property. All mesh levels use the same
Wiener path.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace KacLandau.SDE.Approx

variable {n : ℕ} (γ : ℝ) (m : ℕ)

def innovation (k : ℕ) (p : Wiener.Path) := p (k+1) - p k

def walk (x : Config n) (p : Wiener.Path) : ℕ → Config n :=
  Nat.rec (motive := fun _ => Config n) x (fun k y => update γ m y (innovation k p))

theorem walk_succ (x : Config n) (p : Wiener.Path) (k : ℕ) :
    walk γ m x p (k+1) = update γ m (walk γ m x p k) (innovation k p) := rfl

theorem walk_meas (k : ℕ) :
    Measurable (fun r : Config n × Wiener.Path => walk γ m r.1 r.2 k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact (update_meas γ m).comp (ih.prodMk
      (((measurable_pi_apply _).comp measurable_snd).sub
        ((measurable_pi_apply _).comp measurable_snd)))

theorem walk_adapted (x : Config n) (p q : Wiener.Path) (k : ℕ)
    (e : ∀ t : ℝ≥0, t ≤ k → p t = q t) : walk γ m x p k = walk γ m x q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have v : (k:ℝ≥0) ≤ (↑(k+1:ℕ) : ℝ≥0) := by exact_mod_cast k.le_succ
    have w := ih (fun t l => e t (l.trans v))
    rw [walk_succ,walk_succ,w,innovation,innovation,e _ v,e _ (by simp)]

theorem walk_invariants (x : Config n) (p : Wiener.Path) (k : ℕ) :
    momentum (walk γ m x p k) = momentum x ∧ energy (walk γ m x p k) = energy x := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a := invariants γ m (walk γ m x p k) (innovation k p)
    exact ⟨a.1.trans ih.1,a.2.trans ih.2⟩

def path (ω : Wiener.Path) (t : ℝ≥0) := Wiener.version t ω

theorem path_meas : Measurable path := Measurable.of_eval Wiener.measurable_version

def state (x : Config n) (k : ℕ) (ω : Wiener.Path) := walk γ m x (path ω) k

theorem state_meas (k : ℕ) : Measurable (fun r : Config n × Wiener.Path => state γ m r.1 k r.2) :=
  (walk_meas γ m k).comp (measurable_fst.prodMk (path_meas.comp measurable_snd))

def fresh (k : ℕ) := innovation k ∘ path

theorem fresh_law (k : ℕ) : HasLaw (fresh k) normal Wiener.law :=
  (Wiener.brownian.shift k).toIsPreBrownianReal.hasLaw_eval 1

theorem state_independent (x : Config n) (k : ℕ) :
    IndepFun (state γ m x k) (fresh k) Wiener.law := by
  let a (q : Iic (k:ℝ≥0) → ℝ) (t : ℝ≥0) := q ⟨min t k,min_le_right t (k:ℝ≥0)⟩
  have ma : Measurable a := Measurable.of_eval fun _ => measurable_pi_apply _
  let h (ω : Wiener.Path) (t : Iic (k:ℝ≥0)) := Wiener.version t ω
  have e : state γ m x k = (fun q => walk γ m x (a q) k) ∘ h := by
    funext ω
    exact walk_adapted γ m x _ _ k fun t l => by simp [a,h,path,min_eq_left l]
  rw [e]
  exact (Wiener.brownian.toIsPreBrownianReal.indepFun_shift k).symm.comp
    ((walk_meas γ m k).comp (measurable_const.prodMk ma)) (measurable_pi_apply 1)

theorem state_step (x : Config n) (k : ℕ) (w : Test (Config n)) :
    (∫ ω, w (state γ m x (k+1) ω) ∂Wiener.law) =
      ∫ ω, (collisions γ n).move m w (state γ m x k ω) ∂Wiener.law := by
  let μ := Wiener.law.map (state γ m x k)
  have mx : Measurable (state γ m x k) := (state_meas γ m k).comp
    (measurable_const.prodMk measurable_id)
  have hx : HasLaw (state γ m x k) μ Wiener.law := ⟨mx.aemeasurable,rfl⟩
  have hy := fresh_law k
  have joint : HasLaw (fun ω => (state γ m x k ω,fresh k ω)) (μ.prod normal) Wiener.law := by
    refine ⟨mx.aemeasurable.prodMk hy.aemeasurable,?_⟩
    rw [(state_independent γ m x k).map_prod_eq_prod_map_map mx.aemeasurable
      hy.aemeasurable,hy.map_eq]
  let v := w.comp (update_meas γ m)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  refine (joint.integral_comp v.meas.aestronglyMeasurable).trans ?_
  rw [integral_prod _ (v.integrable _)]
  refine Eq.trans ?_ (hx.integral_comp
    ((collisions γ n).move m w).meas.aestronglyMeasurable).symm
  exact integral_congr_ae (ae_of_all _ fun y => transition γ m y w)

theorem state_expect (x : Config n) (k : ℕ) (w : Test (Config n)) :
    (∫ ω, w (state γ m x k ω) ∂Wiener.law) = (collisions γ n).atStep m k w x := by
  induction k generalizing w with
  | zero => simp [state,walk,Scheme.atStep]
  | succ k ih =>
    rw [state_step,ih,Scheme.atStep,Scheme.atStep,Function.iterate_succ_apply]

end KacLandau.SDE.Approx
end
