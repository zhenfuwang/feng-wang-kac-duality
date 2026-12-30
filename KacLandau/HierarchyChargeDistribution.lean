import KacLandau.HierarchyChargeCover
import KacLandau.HierarchyChargeTensor

/-! # From the distributional Landau equation to the moving patch -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KacLandau.Hierarchy.Exchange
variable {γ M L ε T : ℝ} {P : PDF Velocity} {f : Curve} {a : ScalarField}

open Bridge Compactness
variable {n : ℕ} {u w : Config (n+1) → ℝ} {d : Config (n+1+2) → ℝ} {A : ℝ} {v : Levels}
open Barrier
variable {t : ℝ} {k : ℕ}
variable {s b : ℝ}
open scoped NNReal
open Bridge.Moll

set_option maxHeartbeats 600000 in
def Cylinder.patch (p : Cylinder γ T f a v n k s b) (h : SmoothSolution γ M f a)
    (mom : HighMoment γ (f 0)) (hs : 0 < s) (sb : s < b) (bt : b ≤ T) :
    Patch γ T f a v n k s b := by
  have y := (larger (n+1) k).choose_spec.1
  have d := (larger (n+1) k).choose_spec.2.1
  have u := (larger (n+1) k).choose_spec.2.2
  have q : ∀ᵐ z ∂space (n+1) T, active (densityTest f k s b) (densityTime f a k s b) z →
      hood (n+1) k =ᶠ[𝓝 z.2] fun _ => 1 :=
    ae_of_all _ fun z a' => u _ (active_support f a sb a').2
  refine Patch.of_equation p.equation y d p.state p.product p.rhs p.exchange
    ((hs.trans sb).trans_le bt) p.positive p.extension p.lip p.elliptic p.coeff p.drift
    p.probe p.second q (p.probe_drift h mom hs sb) (p.probe_scalar h mom hs sb)
    (ae_of_all _ fun _ => rfl) (p.support_match sb) (p.weighted_source sb) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht φ m i
  rcases lt_or_ge s t with l|l
  · have lt := hs.trans l
    have w : t ∈ Ioc s T := ⟨l,ht.2⟩
    have r := (h.reference mom).spatial lt
    refine tensor_transport_int h lt (h.strictly_positive mom lt) k s b p.second
      p.coeff p.drift ?_ (fun _ y => p.div_ext r w y) (fun _ y => p.row_ext r w y)
      (fun _ => rfl) (fun _ => rfl) φ m i
    intro x hx a b
    rw [p.extension a b t x (by rw [(Cylinder.hood_one hx).eq_of_nhds]; norm_num),p.matrix t w]
    rfl
  have u : ramp s b t = 0 := by
    rw [ramp,max_eq_left (sub_nonpos.mpr l),min_eq_right (sub_nonneg.mpr sb.le)]
  have w : window s b t = 0 := indicator_of_notMem (fun a => l.not_gt a.1) _
  simp only [(off_time f a k l sb p.H p.B _).2,u,w,sub_self,zero_mul,integral_zero]

def LinearSystem (γ T : ℝ) (f : Curve) (a : ScalarField) (v : Levels) :=
  ∀ n k s b, 0 < s → s < b → b ≤ T → Nonempty (Cylinder γ T f a v n k s b)

theorem LinearSystem.distribution (d : LinearSystem γ T f a v)
    (h : SmoothSolution γ M f a) (mom : HighMoment γ (f 0)) (n : ℕ) :
    Distribution γ T f a v n := by
  intro k s b hs sb bt
  exact (d n k s b hs sb bt).map fun p => p.patch h mom hs sb bt

theorem LinearSystem.unique (d : LinearSystem γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A) :
    ∀ n, 0 < n → ∀ᵐ t ∂times T, v n t =ᵐ[law n (f t).prob] 0 :=
  uniqueness h info mom tp sp m cap (d.distribution h mom)

theorem LinearSystem.differential (d : LinearSystem γ T f a v)
    (h : SmoothSolution γ M f a) (info : FiniteFisher γ (f 0))
    (mom : HighMoment γ (f 0)) (tp : 0 < T)
    (sp : Rows.Spatial f T v) (m : ∀ r, Rows.Joint (v r))
    (cap : ∀ r, Cap (times T) volume (lift f (v r)) A)
    (hn : 0 < n) {D : System f T n} {p : Positive f a} (e : Exhaustive p D)
    (l : LocalLimit γ T f a v n) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Tendsto (fun j => ∫ s in Ioc t T, (D.frames l j).differential s) atTop (𝓝 0) :=
  differential_zero h info mom tp sp m cap (d.distribution h mom) hn e l

end KacLandau.Hierarchy.Exchange
end
