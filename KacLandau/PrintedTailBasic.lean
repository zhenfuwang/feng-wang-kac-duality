import KacLandau.PrintedJumpProfile
import KacLandau.PrintedPacket

/-! # The literal Appendix A data in cutoff units -/

noncomputable section
namespace KacLandau.Appendix.Printed

def V (b ε : ℝ) (x : Velocity) :=
  1 - step b (ε^2 * ‖x‖) + step b (ε^2 * ‖x‖) * Real.exp (-(ε^2 * ‖x‖^2))

def full (b ε : ℝ) (p q : Velocity → ℝ) (x : Velocity) :=
  (p x + q x + ε^4) * V b ε x

def cost (b ε : ℝ) (p q : Velocity → ℝ) (i : Axis) (x : Velocity) :=
  full b ε p q x * (dx i (full b ε p q) x / full b ε p q x - dx i p x / (p x + ε^4))^2

end KacLandau.Appendix.Printed
end
