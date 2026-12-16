import PairModelRoute
import PairModelPeel
import PairModelSieveRuns

/-! A variable order shared by every column of an exact Gram price.
The sequence of supports may be arbitrary. Projection certificates
require a left inverse to avoid aliasing while routing the *input*.
For the squared polynomials the hash planes may alias individual entries,
whose combined correctness is established by the peeling proof. -/
namespace Thomson.DigitRoute
open Thomson.Radix Thomson.Radix.Sieve

structure Settings where
  w : Nat
  a : Nat
  n : Nat
  d : Nat
  keys : Nat

def mon (k j : Nat) : Ideal.Powers :=
  let t := k >>> (24*j)
  (t%16, (t >>> 4)%16, (t >>> 8)%16, (t >>> 12)%16, (t >>> 16)%16, (t >>> 20)%16)
def checkDeg (s : Settings) (j : Nat) := decide (deg (mon s.keys j) ≤ s.d)
def inv (a j : Nat) := (a >>> (12*j)) % 4096

structure Image where
  g : Plan
  p : Plane
  keys : Nat
  back : Nat

def checkRoute (w : Nat) (u : Image) (j : Nat) :=
  let k := address u.p (mon u.keys j)
  path w u.g j == k && inv u.back k == j

def uniform (w n : Nat) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def zeroPack (s : Settings) := (1 <<< s.a)*uniform s.w s.n
def fits (s : Settings) (x : Nat) :=
  (x &&& (((1 <<< (s.a+1))-1)*uniform s.w s.n)) == x

def cost (w : Nat) (u : Image) (d : Nat) (x : Nat) :=
  ((run w u.g x : Int) - d)^2

def total (w : Nat) (u : Image) (d : Nat) (xs : List Nat) :=
  (xs.map (cost w u d)).sum

def paid (w : Nat) (u : Image) (d : Nat) (xs : List Nat) :=
  total w u d xs % (((1 <<< (w*u.p.q) : Nat) : Int)-1)
end Thomson.DigitRoute
