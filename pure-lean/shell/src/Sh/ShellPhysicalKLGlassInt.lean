import ShellPhysicalKLPlaneInt

/-! Packed dyadic projection. 21 190-bit lanes are advanced as a single
natural number. A bias of 2^162 at the input is propagated by each
convex average. Every integer quotient uses directed rounding. -/
namespace Thomson.PackedShell.Plane.Glass
open Profile
def unpackNet (a : Bank) : Net := fun i j => slot 190 (a i) j
def shrink (a : Bank) := midpoint 190 21 163 bin a
def rotate (a : Bank) := transpose 190 21 1 1 a
def column (a : Bank) : Bank := rotate (shrink a)
def right (a : Bank) := column (rev 20 a)
def checks (a : Bank) (g : Nat) : Tree → Bool
  | .accept => under 190 21 165 21 g a
  | .fork l r => checks (column a) g l && checks (right a) g r

def ticket (a : Bank) (g : Nat) (t : Tree) :=
  (foldAnd (fun i => foldAnd (fun j => decide (unpackNet a i j < 2^163)) 21) 21 &&
     decide (g ≤ 2^165)) && checks a g t
end Thomson.PackedShell.Plane.Glass
