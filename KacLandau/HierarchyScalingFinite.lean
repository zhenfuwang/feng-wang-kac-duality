import KacLandau.HierarchyFinite
import KacLandau.HierarchyScalingLimit

/-!
# Rescaling the grouped finite hierarchy

The source table A contains the two inner contributions. The table B
contains the mixed contributions, and its first deletion gives the three
terms with coefficient 1/N. The second deletion of either V or Q counts
both orders of each pair. The following identities specify the splitting
required of the scalar test pairings before taking a limit.
-/

noncomputable section
open Filter
open scoped Topology
namespace KacLandau.Hierarchy.Scaling
open Term

structure Split {N : ℕ} (A B V Q : Table N) (s : Labels N) (u : Term → ℝ) : Prop where
  inner : A s = u innerSame + u innerDrop
  mixed : B s = u external + u outerExchange + u outerSelf
  mixedDrop : down B s = u outerReplace + u externalDrop + u diagonalDrop
  interaction : V s = u pairUpTwo
  interactionDrop : down V s = u pairUp
  interactionDropTwo : down (down V) s = 2 * u kernelSame
  transport : Q s = u scoreUp
  transportDrop : down Q s = u singleSame
  transportDropTwo : down (down Q) s = 2 * u scoreDrop

theorem Split.tested_eq {N : ℕ} {A B V Q : Table N} {s : Labels N} {u : Term → ℝ}
    (h : Split A B V Q s u) : tested s.card N u = correlationRhs A B V Q s := by
  rw [correlationRhs,h.inner,h.mixed,h.mixedDrop,h.interaction,h.interactionDrop,
    h.interactionDropTwo,h.transport,h.transportDrop,h.transportDropTwo]
  simp [tested,terms,coefficient]
  ring

/-- Convergence of the rescaled grouped RHS on scalar test pairings.
Label sets and ambient particle numbers are allowed to vary. -/
theorem correlationRhs_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (h : Tendsto N l atTop) (n : ℕ)
    {A B V Q : ∀ j, Table (N j)} {s : ∀ j, Labels (N j)}
    {u : ι → Term → ℝ} {v : Term → ℝ}
    (hs : ∀ᶠ j in l, (s j).card = n)
    (split : ∀ᶠ j in l, Split (A j) (B j) (V j) (Q j) (s j) (u j))
    (p : ∀ i, Tendsto (fun j => rescale n (N j) (u j) i) l (𝓝 (v i))) :
    Tendsto (fun j => weight (N j) n * correlationRhs (A j) (B j) (V j) (Q j) (s j))
      l (𝓝 (limiting n v)) := by
  refine (tested_limit h n p).congr' ?_
  filter_upwards [hs,split] with j hj dj
  rw [← dj.tested_eq,hj]

end KacLandau.Hierarchy.Scaling
end
