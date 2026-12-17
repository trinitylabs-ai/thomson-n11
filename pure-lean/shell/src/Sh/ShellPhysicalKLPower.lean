import ShellPhysicalKLBank
namespace Thomson.PackedShell
def scale : Nat := 11085360
def gain : Nat := 2^28

def matrix (U i j : Nat) := (U >>> (28*(22*i+j))) &&& (2^28-1)

/-- Process a complete axis without any division. Column 21 supplies
a nonnegative bias correction, identical in each of the n lanes. -/
def power (m n b U : Nat) (a : Bank) : Bank :=
  fun i => foldPlus (fun j => matrix U i j * a j) (i+1) +
    matrix U i 21 * tile m n b

def under (m n bits d b : Nat) (a : Bank) : Bool :=
  signTest m n bits d (fun i => a i + tile m n (2^bits-b))

def build (m n b U : Nat) (rows : Bank) : Bank :=
  let r := transpose m 21 1 441 (power m n b U rows)
  let u := transpose m 21 21 21 (power m n (b*gain) U r)
  let v := transpose m 21 441 1 (power m n (b*gain^2) U u)
  power m n (b*gain^3) U v
end Thomson.PackedShell
