import PrismCycle
/-! A bound from two nonnegative packed integers. The bitwise operations
only propose the integers. The final tests are independent of how the pair
was obtained and verify all signs, wraparound, and the final digit total. -/
namespace Thomson.Prism.Cycle
def high (w b n u : Nat) :=
  let selected := (u >>> b) &&& rep w n
  ((2^b-1)*selected) &&& u

def tally (w b n y z limit : Nat) : Bool :=
  narrow w b n y && narrow w b n z &&
    decide ((y+z) % (2^w-1) ≤ limit)

def debit (w b n : Nat) (t : Int) (limit : Nat) :=
  let u := sample w b n t
  let y := high w b n u
  let z := y + pad w b n - u
  decide (u ≤ y + pad w b n) && tally w b n y z limit
end Thomson.Prism.Cycle
