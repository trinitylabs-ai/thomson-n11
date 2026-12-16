/-! Parity blocks for the solid Legendre polynomials in three variables.
The checker needs only Lean integer reduction. In a given parity class
a monomial has exponent 2i+h with h the indicator of the first q coordinates.
The coefficient of A^(2i+h) B^(2j+h) in the homogeneous Legendre kernel
is the sum over exponents 2s+h of (A.B)^(l-2k), k = |i|-|s|.
After cancellation of the three multinomials against the Legendre coefficient
the numerator is (-1)^k (2l-2k)! k!, with denominator
(l-k)! * (2s+h)! * (i-s)! * (j-s)! (last three are multi-factorials). -/

namespace Thomson.Solid
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev I3 := Nat × Nat × Nat

def fact : Nat → Nat
  | 0 => 1
  | x+1 => (x+1) * fact x

def basis (w : Nat) : List I3 :=
  (List.range (w+1)).flatMap fun a =>
    (List.range (w-a+1)).map fun b => (a, b, w-a-b)

def fac3 (a b c : Nat) := fact a * fact b * fact c

def summand (l q w : Nat) (i j : I3) (a b c : Nat) : Int :=
  let k := w-a-b-c
  let d := fact (l-k) *
    fac3 (2*a + (if 0 < q then 1 else 0))
         (2*b + (if 1 < q then 1 else 0))
         (2*c + (if 2 < q then 1 else 0)) *
    fac3 (i.1-a) (i.2.1-b) (i.2.2-c) *
    fac3 (j.1-a) (j.2.1-b) (j.2.2-c)
  let v : Int := (fact (2*(l-k))*fact k / d : Nat)
  if k % 2 == 0 then v else -v

def coef (l q : Nat) (i j : I3) : Int :=
  ((List.range (min i.1 j.1 + 1)).map fun a =>
    ((List.range (min i.2.1 j.2.1 + 1)).map fun b =>
      ((List.range (min i.2.2 j.2.2 + 1)).map fun c =>
        summand l q ((l-q)/2) i j a b c).sum).sum).sum

def gram : List Nat → List Int → List Int → Int
  | [], _, _ => 0
  | w::ws, f, g =>
    (w:Int) * f.headD 0 * g.headD 0 + gram ws f.tail g.tail

structure Block where
  den : Nat
  weights : List Nat
  rows : List (I3 × List Int)

def Block.check (r : Block) (l q : Nat) : Bool :=
  (r.den > 0) && (r.rows.map Prod.fst == basis ((l-q)/2)) &&
  r.rows.all fun i => r.rows.all fun j =>
    r.den * coef l q i.1 j.1 == gram r.weights i.2 j.2

end Thomson.Solid
