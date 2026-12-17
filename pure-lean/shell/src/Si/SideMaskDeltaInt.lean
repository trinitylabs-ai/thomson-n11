import SideSupport6

namespace Thomson.PackedShell.SideMask6
open Convolution

def gapWord (a b : Nat) : Nat := (a-b)+(b-a)
def paired (x : Ends) (b d p q : Bank) : Bool :=
  let word := gapWord x.lp x.ln
  let sq := word * word
  compareRaw (grid * join b) (grid * join p + sq) &&
    compareRaw (grid * join d + sq) (grid * join q)

theorem paired_ok {x : Ends} {b d p q : Bank} (h : paired x b d p q = true) :
    compareRaw (grid * join b) (grid * join p + gapWord x.lp x.ln * gapWord x.lp x.ln) = true ∧
    compareRaw (grid * join d + gapWord x.lp x.ln * gapWord x.lp x.ln) (grid * join q) = true :=
  by simpa only [paired, Bool.and_eq_true] using h
#print axioms paired_ok
end Thomson.PackedShell.SideMask6
