/-! Mask-controlled routing over fixed-width unsigned limbs. A route
is only an integer arithmetic hint until each path, mask, and required
destination has a kernel proof. -/
namespace Thomson.DigitRoute

structure Gate where
  d : Nat
  swap : Bool
  mask : Nat

abbrev Plan := List Gate

def packet (w : Nat) (i v : Nat) := v <<< (w*i)
def transfer (w : Nat) (g : Gate) (x : Nat) : Nat :=
  let y := if g.swap then (x ^^^ (x >>> (w*g.d))) &&& g.mask else x &&& g.mask
  x ^^^ y ^^^ (y <<< (w*g.d))

def run (w : Nat) : Plan → Nat → Nat
  | [],x => x
  | g::r,x => run w r (transfer w g x)

def move (w : Nat) (g : Gate) (i : Nat) :=
  if g.mask.testBit (w*i) then i+g.d
  else if g.swap && g.d ≤ i && g.mask.testBit (w*(i-g.d)) then i-g.d else i

def path (w : Nat) : Plan → Nat → Nat
  | [],i => i
  | g::r,i => path w r (move w g i)

/-- A smooth mask has no transition strictly inside a limb,
and a swap mask never selects both members of a switched pair. -/
def smooth (w n : Nat) (g : Gate) : Bool :=
  let top := 1 <<< (w*n)
  let middle := (top-1) - (top-1)/((1 <<< w)-1)
  g.mask < top && ((g.mask ^^^ (g.mask <<< 1)) &&& middle == 0) &&
    (!g.swap || (g.mask &&& (g.mask <<< (w*g.d)) == 0))

end Thomson.DigitRoute
