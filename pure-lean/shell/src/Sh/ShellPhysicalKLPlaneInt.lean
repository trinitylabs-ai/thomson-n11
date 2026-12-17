import ShellPhysicalKLProfileInt

/-! Two-dimensional Bernstein certificates in a single orthant.
The matrix indices are i and k. All j,l coefficients pay their
common lower bound before any subdivision. -/
namespace Thomson.PackedShell.Plane
open Profile
abbrev Net := Nat → Bank
inductive Tree where
  | accept
  | fork (left right : Tree)

def inside (p : Bank) (a : Bank) : Bool :=
  foldAnd (fun i => decide (p i ≤ 2^165)) 21 &&
  signTest 166 441 165 21
    (fun k => a k + tile 166 441 (2^165 - p k))

def lane (a : Bank) (i : Nat) := transpose 166 21 21 1 (core 166 (2^50) a i)

def enclosed (a : Bank) (p : Net) :=
  foldAnd (fun i => inside (p i) (lane a i)) 21

def mirror (p : Net) : Net := fun i => p (20-i)

def left (p : Net) : Net :=
  fun i k => 2^(20-k) * halfSum (fun j => p j i) k

def check (p : Net) (g : Nat) : Tree → Bool
  | .accept => foldAnd (fun i => foldAnd (fun j => decide (g ≤ p i j)) 21) 21
  | .fork l r => check (left p) (2^20*g) l && check (left (mirror p)) (2^20*g) r

/-- Index profiles may be given as a packed list of 21 unscaled integers
at each bank i. The offset is added here, then verified on the decoded data. -/
def decode (p : Bank) : Net := fun i j =>
  2^162 - (2^60 * scale^4) + slot 64 (p i) j * scale^4

end Thomson.PackedShell.Plane
