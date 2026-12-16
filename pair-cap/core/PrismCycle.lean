import PairModelPanels
namespace Thomson.Prism.Cycle

def modulus (w n : Nat) : Nat := (1 <<< (w*n)) - 1
def rep (w n : Nat) := modulus w n / (2^w-1)

/-- The residual has a known bias in each slot. It is checked once by a mask. -/
def pad (w b n : Nat) := 2^b * rep w n
def narrow (w b n x : Nat) :=
  (x &&& ((2^(b+1)-1)*rep w n)) == x
def sample (w b n : Nat) (t : Int) :=
  ((t + pad w b n) % (modulus w n:Int)).toNat
def checked (w b n : Nat) (t : Int) :=
  narrow w b n (sample w b n t)
end Thomson.Prism.Cycle
