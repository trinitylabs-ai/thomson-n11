import PairModelPanels
import PairModelIdealChunk

/-! Exact signed Kronecker contractions for three-variable weighted
sums of squares.  The support is a tetrahedron in exponent space.
Indices `x+25*y+625*z` add without carry through degree 24.  Each
x-line is packed once using a centered signed-limb representation.
No polynomial is identified merely from random evaluations. -/
namespace Thomson.Radix.Kron
open Panel

abbrev Crop := List (List Nat)

def lineOk (w b : Nat) : Nat → List Nat → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,x::xs => fits w b (n+1) x && lineOk w b n xs
def cropOk (w b : Nat) : Nat → Crop → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,x::xs => lineOk w b (n+1) x && cropOk w b n xs
def line (w b : Nat) : Nat → List Nat → Int
  | _,[] => 0
  | n,x::xs => centered w b n x + line w b (n-1) xs * ((1 <<< (w*25) : Nat):Int)
def crop (w b : Nat) : Nat → Crop → Int
  | _,[] => 0
  | n,x::xs => line w b n x + crop w b (n-1) xs * ((1 <<< (w*625) : Nat):Int)

def squares (w b n : Nat) : List Crop → Int
  | [] => 0
  | x::xs => (crop w b n x)^2 + squares w b n xs

/-- A, B denote coefficient magnitude bits of input and result.
n is one more than the degree of each square root polynomial. -/
structure Plan where
  w : Nat
  a : Nat
  b : Nat
  n : Nat
  weight : Vec

def deg (i : Nat) := i%25 + i/25%25 + i/625
def budget (n a : Nat) := n^3*2^a
def Checked (z : Plan) (xs : List Crop) (out : Crop) : Prop :=
  z.a < z.w ∧ z.b < z.w ∧ z.n ≤ 13 ∧
  z.weight.all (fun t => decide (deg t.1 + 2*(z.n-1) ≤ 24)) = true ∧
  xs.all (cropOk z.w z.a z.n) = true ∧ cropOk z.w z.b 25 out = true ∧
  mass z.weight * (xs.length * (budget z.n z.a)^2) + budget 25 z.b < 2^z.w ∧
  code (2^z.w) z.weight * squares z.w z.a z.n xs = crop z.w z.b 25 out
instance (z : Plan) (xs : List Crop) (out : Crop) : Decidable (Checked z xs out) := by
  unfold Checked; infer_instance
end Thomson.Radix.Kron
