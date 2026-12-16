import Prices260
import Mathlib.Analysis.Real.Pi.Bounds

/-! The concrete threshold tuple has ample slack even with π < 3.1416.
No numerical certificate or graph geometry hypothesis is added here.
The argument is conditional on the seven universal Q72 support bounds. -/
namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs Real

/-- The seven local inequalities in the A,B,C,D,R,F,G order. -/
abbrev FixedSupports : Prop := Seven 123 1929 1424 3256 (-1637) 812 1231

theorem paid_slack : (7664:ℝ)/1000 < 23444 - 3730*(2*π) := by
  linarith only [Real.pi_lt_d4]

theorem exclude_fixed (cost : FixedSupports)
    (p : Configuration 11) (h : Registered.Cell 260 p) : False := by
  exact exclude260 cost (by linarith only [paid_slack]) p h

end Thomson.G260
#print axioms Thomson.G260.paid_slack
#print axioms Thomson.G260.exclude_fixed
