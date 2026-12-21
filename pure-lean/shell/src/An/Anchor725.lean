import Init
namespace Anchor725
def q : Int := 262144
def D : Int := 2^72
def U : Int := 10000000
structure A where
  id : Nat
  mode : Nat
  x : Int
  y : Int
  z : Int
  fee : Int
  k : Nat
  poly : Nat
def coef (p i : Nat) : Int :=
  Int.ofNat ((p >>> (88*i)) % 2^88) - 2^87
def evalQ (p : Nat) (x y z : Int) : Int :=
  (coef p 0) * q^4 +
  (coef p 1) * z^1 * q^3 +
  (coef p 2) * z^2 * q^2 +
  (coef p 3) * z^3 * q^1 +
  (coef p 4) * z^4 * q^0 +
  (coef p 5) * y^1 * q^3 +
  (coef p 6) * y^1 * z^1 * q^2 +
  (coef p 7) * y^1 * z^2 * q^1 +
  (coef p 8) * y^1 * z^3 * q^0 +
  (coef p 9) * y^2 * q^2 +
  (coef p 10) * y^2 * z^1 * q^1 +
  (coef p 11) * y^2 * z^2 * q^0 +
  (coef p 12) * y^3 * q^1 +
  (coef p 13) * y^3 * z^1 * q^0 +
  (coef p 14) * y^4 * q^0 +
  (coef p 15) * x^1 * q^3 +
  (coef p 16) * x^1 * z^1 * q^2 +
  (coef p 17) * x^1 * z^2 * q^1 +
  (coef p 18) * x^1 * z^3 * q^0 +
  (coef p 19) * x^1 * y^1 * q^2 +
  (coef p 20) * x^1 * y^1 * z^1 * q^1 +
  (coef p 21) * x^1 * y^1 * z^2 * q^0 +
  (coef p 22) * x^1 * y^2 * q^1 +
  (coef p 23) * x^1 * y^2 * z^1 * q^0 +
  (coef p 24) * x^1 * y^3 * q^0 +
  (coef p 25) * x^2 * q^2 +
  (coef p 26) * x^2 * z^1 * q^1 +
  (coef p 27) * x^2 * z^2 * q^0 +
  (coef p 28) * x^2 * y^1 * q^1 +
  (coef p 29) * x^2 * y^1 * z^1 * q^0 +
  (coef p 30) * x^2 * y^2 * q^0 +
  (coef p 31) * x^3 * q^1 +
  (coef p 32) * x^3 * z^1 * q^0 +
  (coef p 33) * x^3 * y^1 * q^0 +
  (coef p 34) * x^4 * q^0

def n (a : A) : Int :=
  if a.mode = 2 then (q+a.z-a.x-a.y)*q else a.z*q-a.x*a.y
def v (a : A) : Int :=
  if a.mode = 2 then 4*(q-a.x)*(q-a.y)*q^2 else (q^2-a.x^2)*(q^2-a.y^2)
def sn (a : A) : Int := if a.mode = 1 then n a else -n a
def credit (a : A) : Int :=
  let value := evalQ a.poly a.x a.y a.z
  let coeff := if a.mode = 1 then value else -value
  (a.fee + (if a.mode = 1 then 0 else 31415920)) * D^2 +
    U * (coeff - (a.k:Int)*2^126)
def scale : Int := 2^128
def up (k : Nat) : Nat → Int
  | 0 => scale - (k:Int)^2 * 2^63 + (k:Int)^4
  | j+1 => -((-(2*(up k j)^2))/scale)-scale
def high (k : Nat) := -((-up k 14)/2^56)
def good (i h : Int) (k : Nat) : Bool :=
  decide (k ≤ 823549) &&
  (let c := high k
   if 0 ≤ c then decide (0 ≤ i ∧ c^2*h ≤ i^2*(2^72)^2)
   else decide (0 ≤ i ∨ i^2*(2^72)^2 ≤ c^2*h))
def check (a : A) : Bool :=
  decide (a.mode ≤ 2 ∧ 0 ≤ a.fee ∧ 0 < v a ∧ 0 < credit a) &&
    good (sn a * 2^108) (v a * 2^216) a.k
end Anchor725
#print axioms Anchor725.check
