import PairModelPack
import PairModelSolidScale

/-! Common integer curve operator. For z = chord-1, t = 1 - (1+z)^2/2,
the row A_q evaluates to 8^q (1+z) t^q in the Chebyshev basis.  Rows
of the pair arm start at one; ν₁ = 1−ν₀ is eliminated only at the end.
The first slot in a T24 charge is the constant, and local slots 1..49
correspond to the global coordinates 551..599. -/

namespace Thomson.Radix.Curve
open Thomson.Solid

def products (i j : Nat) : Vec := [(i+j,1),(if j ≤ i then i-j else j-i,1)]
def step (u : Vec) : Vec :=
  u.flatMap fun (i,c) =>
     scale c (products i 0) ++ scale (-4*c) (products i 1) ++ scale (-c) (products i 2)

def pivot (v : Vec) : Vec :=
  v.flatMap fun (i,c) =>
    match i with
    | 0 => [(1,c)]
    | 1 => [(0,c),(1,-c)]
    | j+2 => [(j+2,c)]

def scale0 : Nat := 2^24 * 8^24
def scaleL : Nat := 10 * scale0
def weight (l k : Nat) : Int :=
  10 * signed l k * ((2^(24-l) * 8^(24-(l-2*k)) : Nat) : Int)

def generate (A : Nat → Vec) (l : Nat) : Vec :=
  (0,scale0) :: (List.range (l/2+1)).flatMap fun k =>
    scale (weight l k) (pivot (A (l-2*k)))

def combine (W : Nat → Nat) (Z : Nat → Vec) : Vec :=
  (List.range 24).flatMap fun i => scale (W (i+1)) (Z (i+1))

end Thomson.Radix.Curve
