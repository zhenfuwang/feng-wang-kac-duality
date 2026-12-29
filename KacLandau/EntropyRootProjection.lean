import KacLandau.EntropyRootCompatibility

/-!
# Reconstruction of the transverse Cartesian gradient

For each ordered particle pair the three independent rotation fields
determine the component of the relative gradient orthogonal to the
relative velocity. No longitudinal derivative is needed.
-/

noncomputable section
open MeasureTheory Filter Set Real Finset
open scoped Topology
namespace KacLandau.Barrier.Entropy.Root

variable {n : ℕ} {γ : ℝ} {g : PDF (Config n)} {D : Label n → Config n → ℝ}

def recover (z : Velocity) (d : Mat) (b : Axis) :=
  2 * (∑ c, z c * d c b) / ‖z‖^2

def projected (D : Label n → Config n → ℝ) (i j : Fin n) (x : Config n) : Vec :=
  recover (x i - x j) (fun a b => D (i,j,a,b) x)

theorem recover_eq {z : Velocity} {d : Mat} (p : z ≠ 0)
    (h : ∀ a b c, z c * d a b = z a * d c b - z b * d c a) (a b : Axis) :
    z a * recover z d b - z b * recover z d a = 2 * d a b := by
  have r : ‖z‖^2 * d a b =
      z a * (∑ c, z c * d c b) - z b * (∑ c, z c * d c a) := by
    rw [EuclideanSpace.real_norm_sq_eq,sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    linear_combination z c * h a b c
  unfold recover
  have y := norm_pos_iff.mpr p
  field_simp
  linear_combination -r

theorem spin_dot (z : Velocity) (p : Vec) (a b : Axis) :
    dot (spin a b z).ofLp p = z a * p b - z b * p a := by
  simp [dot,spin,sub_mul,Finset.sum_sub_distrib]

theorem representation (w : AngularRoot γ g D) :
    ∀ᵐ x, ∀ i j a b, D (i,j,a,b) x =
      dot (spin a b (x i - x j)).ofLp (projected D i j x) / 2 := by
  filter_upwards [cyclic w] with x hx
  intro i j a b
  rw [spin_dot]
  by_cases p : x i - x j = 0
  · rw [w.diagonal (i,j,a,b) x p,p]
    simp
  rw [projected,recover_eq p (hx i j)]
  ring

theorem orthogonal (w : AngularRoot γ g D) :
    ∀ᵐ x, ∀ i j, dot (x i - x j).ofLp (projected D i j x) = 0 := by
  filter_upwards [compatible w] with x hx
  obtain ⟨F,_,a⟩ := hx
  intro i j
  let z := x i - x j
  have e (b c : Axis) : D (i,j,c,b) x = -D (i,j,b,c) x := by
    refine tendsto_nhds_unique ((a (i,j,c,b)).congr fun m => ?_) (a (i,j,b,c)).neg
    simp only [tangent,firstV,rel,spin,map_smul,map_sub,smul_eq_mul]
    ring
  have k : (∑ b, ∑ c, z b * (z c * D (i,j,c,b) x)) = 0 := by
    have t : (∑ b, ∑ c, z b * (z c * D (i,j,c,b) x)) =
        -(∑ b, ∑ c, z b * (z c * D (i,j,c,b) x)) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [e b c]
      ring
    linarith
  change (∑ b, z b * (2 * (∑ c, z c * D (i,j,c,b) x) / ‖z‖ ^ 2)) = 0
  simp only [← mul_sum] at k
  simp only [← mul_div_assoc,mul_left_comm (z _) (2:ℝ),← sum_div,← mul_sum,k,
    mul_zero,zero_div]

end KacLandau.Barrier.Entropy.Root
end
