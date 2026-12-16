import CurveData
import GridPoly

/-! Integer skeleton. No Chebyshev or Bernstein transform is imported.
The first two columns and the recurrence are checked on the whole interval
as polynomial identities. -/
namespace Thomson.Curve
open Thomson.GridPoly (Poly add scale mul)

def weightFactor (i : Nat) : Nat :=
  [1,11,55,165,330,462,462,330,165,55,11,1].getD i 0

def power (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mul p (power p n)

def basis (i : Nat) : Poly :=
  scale (weightFactor i) (mul (power [0,1] i) (power [1,-1] (11-i)))

def partialCol (k : Nat) : Nat → Poly
  | 0 => []
  | n+1 => add (partialCol k n) (scale ((mat.getD n []).getD k 0) (basis n))

def col (k : Nat) := partialCol k 12
def vanishes (p : Poly) : Bool := p.all (fun z => z == 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem baseZero : vanishes (add (col 0) [-(den : Int)]) = true := by decide +kernel

theorem baseOne :
    vanishes (add (scale 100 (col 1)) (scale (den : Int) [100,-157])) = true := by
  decide +kernel

theorem recurrence : ∀ i : Fin 10, vanishes
    (add (scale 100 (add (col (i.val+2)) (col i.val))) (mul [200,-314] (col (i.val+1)))) = true := by
  decide +kernel

end Thomson.Curve
#print axioms Thomson.Curve.recurrence
