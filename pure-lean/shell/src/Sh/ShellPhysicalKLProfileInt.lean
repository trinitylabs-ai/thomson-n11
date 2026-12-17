import ShellPhysicalKLSignedRows

/-! A certified lower profile for each oriented tensor. Pay the integer
minimum on each slab once, then use one or more scalar de Casteljau
steps. The point of a profile is to avoid 21³ separate split trees. -/
namespace Thomson.PackedShell.Profile

def lowerAt (a : Bank) (i g : Nat) :=
  decide (g ≤ 2^165) && under 166 441 165 21 g (core 166 (2^50) a i)

def profile (a p : Bank) := foldAnd (fun i => lowerAt a i (p i)) 21

def bin (i j : Nat) := matrix U i j / matrix U j j

def halfSum (p : Bank) (i : Nat) := foldPlus (fun j => bin i j * p j) 21

def reflection (p : Bank) : Bank := fun j => p (20-j)

def verifies (p : Bank) (g : Nat) :=
  foldAnd (fun i => decide (2^i*g ≤ halfSum p i)) 21

def target (g : Nat) := 2^162 + scale^4*g

def good (p : Bank) (g : Nat) :=
  verifies p (target g) && verifies (reflection p) (target g)

end Thomson.PackedShell.Profile
