import ShellPhysicalKLSlab

namespace Thomson.PackedShell
def chain (n a b : Nat) := a ||| (b <<< (166*n))
def tailPad (n l a : Nat) := chain n a (tile 166 (l-n) (2^50))
def filled (n : Nat) := tile 166 n (2^50)
def oddRun (s t : Nat) :=
  tile (166*21*s) t ((tile (166*2*s) 10 (2^(166*s)-1)) <<< (166*s))

def oddMask (flag i : Nat) : Nat :=
  (if flag.testBit 0 && i.testBit 0 then 2^(166*9261)-1 else 0) ^^^
  (if flag.testBit 1 then oddRun 441 1 else 0) ^^^
  (if flag.testBit 2 then oddRun 1 441 else 0) ^^^
  (if flag.testBit 3 then oddRun 21 21 else 0)

def signed (p q : Bank) (flag : Nat) : Bank :=
  fun i => p i ^^^ ((p i ^^^ q i) &&& oddMask flag i)

def fitsCheck (x : Bank) (i : Nat) : Bool :=
  (x i &&& tile 166 9261 (2^51-1)) == x i
end Thomson.PackedShell
