/-! The calculation layer uses Init only. A bank is a row of natural numbers
carrying 21 independent slabs. A slab carries the other three axes as
76-bit lanes, lexicographically. The leading axis changes by exchanging
the bank number with the digit of the lane address at stride s. -/
namespace Thomson.PackedShell

abbrev Bank := Nat → Nat

def tile (m n x : Nat) : Nat := x * ((2 ^ (m*n) - 1) / (2^m - 1))

def slot (m word lane : Nat) : Nat :=
  (word >>> (m*lane)) &&& (2^m-1)

def foldOr (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => foldOr f k ||| f k

def foldPlus (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => foldPlus f k + f k

def foldAnd (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => foldAnd f k && f k

/-- n rows of s slots per block, t blocks. -/
def columnMask (m n s t : Nat) := tile (m*n*s) t (2^(m*s) - 1)

def transpose (m n s t : Nat) (a : Bank) : Bank :=
  fun i => foldOr (fun j =>
    ((a j >>> (m*s*i)) &&& columnMask m n s t) <<< (m*s*j)) n

/-- Generic midpoint transform. Each result is biased by 2^50; 51 bits
cover both positive and negative input values. W i j = i choose j. -/
def midpoint (m n bits : Nat) (W : Nat → Nat → Nat) (a : Bank) : Bank :=
  fun i => ((foldPlus (fun j => W i j*a j) (i+1)) >>> i) &&& tile m n (2^bits-1)

def rev (d : Nat) (a : Bank) : Bank := fun i => a (d-i)

def signTest (m n k d : Nat) (a : Bank) : Bool :=
  let T := tile m n (2^k)
  foldAnd (fun i => (a i &&& T) == T) d

end Thomson.PackedShell
