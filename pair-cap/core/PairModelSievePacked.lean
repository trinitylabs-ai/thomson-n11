import PairModelPeel
import PairModelKronSlice

/-! First three powers use radix 17 inside a slab. Each of three
planes shifts these *same* slab coefficients to a different address.
The resulting column is squared modulo b^q−1. -/
namespace Thomson.Radix.Sieve
open Ideal Panel Kron

structure Job where
  w : Nat
  a : Nat
  n : Nat

abbrev Patch := Powers × Crop
abbrev Sheet := List Patch

def width (s : Job) (x : Powers) := s.n-deg x
def admissible (s : Job) (u : Sheet) :=
  u.all (fun t => cropOk s.w s.a (width s t.1) t.2)

def lane (w a : Nat) : Nat → List Nat → Int
  | _,[] => 0
  | n,x::xs => centered w a n x + lane w a (n-1) xs * ((1 <<< (w*17) : Nat):Int)
def layer (w a : Nat) : Nat → Crop → Int
  | _,[] => 0
  | n,x::xs => lane w a n x + layer w a (n-1) xs * ((1 <<< (w*289) : Nat):Int)

def shift (p : Plane) (s : Job) (t : Patch) : Int :=
  layer s.w s.a (width s t.1) t.2 * ((1 <<< (s.w * address p t.1) : Nat):Int)
def amountSheet (p : Plane) (s : Job) (u : Sheet) : Int := (u.map (shift p s)).sum
def cycleSize (p : Plane) (s : Job) : Int := ((1 <<< (s.w*p.q):Nat):Int)-1
def score (p : Plane) (s : Job) (u : Sheet) : Int := (amountSheet p s u)^2 % cycleSize p s

def populate (s : Job) (indices : List Powers) (cs : List Nat) : Sheet :=
  indices.zipWith (fun x z => (x, colPack ⟨s.w,s.a,0,width s x,[]⟩ z)) cs

end Thomson.Radix.Sieve
