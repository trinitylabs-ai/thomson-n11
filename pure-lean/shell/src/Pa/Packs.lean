import T537Int
namespace Packs
open Box725 Anchor725 BoxFirst537
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
def bits : Nat := 640
def mask : Nat → Nat
  | 0 => 2^(bits-1)
  | j+1 => let m := mask j; Nat.add m (Nat.shiftLeft m (bits * (2^j)))
def pass (p : Int) : Bool :=
  let m := mask 12
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
def f (x d : Int) (i : Nat) := x^i*d^(4-i)
def packed (p : Nat) (x y z a b c : Int) : Int :=
  coef p 0 * q^4 * f x a 0 * f y b 0 * f z c 0 +
  coef p 1 * q^3 * f x a 0 * f y b 0 * f z c 1 +
  coef p 2 * q^2 * f x a 0 * f y b 0 * f z c 2 +
  coef p 3 * q^1 * f x a 0 * f y b 0 * f z c 3 +
  coef p 4 * q^0 * f x a 0 * f y b 0 * f z c 4 +
  coef p 5 * q^3 * f x a 0 * f y b 1 * f z c 0 +
  coef p 6 * q^2 * f x a 0 * f y b 1 * f z c 1 +
  coef p 7 * q^1 * f x a 0 * f y b 1 * f z c 2 +
  coef p 8 * q^0 * f x a 0 * f y b 1 * f z c 3 +
  coef p 9 * q^2 * f x a 0 * f y b 2 * f z c 0 +
  coef p 10 * q^1 * f x a 0 * f y b 2 * f z c 1 +
  coef p 11 * q^0 * f x a 0 * f y b 2 * f z c 2 +
  coef p 12 * q^1 * f x a 0 * f y b 3 * f z c 0 +
  coef p 13 * q^0 * f x a 0 * f y b 3 * f z c 1 +
  coef p 14 * q^0 * f x a 0 * f y b 4 * f z c 0 +
  coef p 15 * q^3 * f x a 1 * f y b 0 * f z c 0 +
  coef p 16 * q^2 * f x a 1 * f y b 0 * f z c 1 +
  coef p 17 * q^1 * f x a 1 * f y b 0 * f z c 2 +
  coef p 18 * q^0 * f x a 1 * f y b 0 * f z c 3 +
  coef p 19 * q^2 * f x a 1 * f y b 1 * f z c 0 +
  coef p 20 * q^1 * f x a 1 * f y b 1 * f z c 1 +
  coef p 21 * q^0 * f x a 1 * f y b 1 * f z c 2 +
  coef p 22 * q^1 * f x a 1 * f y b 2 * f z c 0 +
  coef p 23 * q^0 * f x a 1 * f y b 2 * f z c 1 +
  coef p 24 * q^0 * f x a 1 * f y b 3 * f z c 0 +
  coef p 25 * q^2 * f x a 2 * f y b 0 * f z c 0 +
  coef p 26 * q^1 * f x a 2 * f y b 0 * f z c 1 +
  coef p 27 * q^0 * f x a 2 * f y b 0 * f z c 2 +
  coef p 28 * q^1 * f x a 2 * f y b 1 * f z c 0 +
  coef p 29 * q^0 * f x a 2 * f y b 1 * f z c 1 +
  coef p 30 * q^0 * f x a 2 * f y b 2 * f z c 0 +
  coef p 31 * q^1 * f x a 3 * f y b 0 * f z c 0 +
  coef p 32 * q^0 * f x a 3 * f y b 0 * f z c 1 +
  coef p 33 * q^0 * f x a 3 * f y b 1 * f z c 0 +
  coef p 34 * q^0 * f x a 4 * f y b 0 * f z c 0
def rat (p d : Int) :=
  let m := 8*d
  let r := 9*d - 8*p
  ((6*431176 - 6)*m^2 - 3*431176*r^2)*m + (6*m^2-r^2)*r*902267
def model (p : Nat) (x y z a b c : Int) :=
  let v := packed p x y z a b c
  let d := q^8*(a*b*c)^4
  let f0 := 2499*q^2*a^2*b^2 - 1250*(x^2*b^2+y^2*a^2)
  let n := z*q*a*b - x*y*c
  let w := rat v d * f0 * c - 2500*6000000*(8*d)^3*n*a*b
  pass (4*v - 3*d) && pass (3*d-2*v) && pass w
def run (p : Nat) (b : B) :=
  let i : Int := Int.ofNat (Nat.shiftLeft 1 bits)
  let j : Int := Int.ofNat (Nat.shiftLeft 1 (16*bits))
  let k : Int := Int.ofNat (Nat.shiftLeft 1 (256*bits))
  model p (b.x.l + b.x.h*i) (b.y.l + b.y.h*j) (b.z.l + b.z.h*k)
    (1+i) (1+j) (1+k)
end Packs
