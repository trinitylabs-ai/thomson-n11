import Anchor725
namespace Box725
open Anchor725
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
structure I where
  l : Int
  h : Int
structure B where
  x : I
  y : I
  z : I
def scalar (k : Int) : I := ⟨k,k⟩
def plus (a b : I) : I := ⟨a.l+b.l,a.h+b.h⟩
def minus (a b : I) : I := ⟨a.l-b.h,a.h-b.l⟩
def times (a b : I) : I :=
  let p := a.l*b.l
  let r := a.l*b.h
  let s := a.h*b.l
  let t := a.h*b.h
  ⟨min (min p r) (min s t),max (max p r) (max s t)⟩
def byNat (a : I) (k : Nat) : I := ⟨a.l*k,a.h*k⟩
def cut (a : I) : Int := (a.l+a.h)/2
def halfL (a : I) : I := ⟨a.l,cut a⟩
def halfH (a : I) : I := ⟨cut a,a.h⟩
def valid (a : I) : Bool :=
  decide (-225*q ≤ 1000*a.l ∧ 1000*a.h ≤ 567*q)
def mid (a : A) (b : B) (k : Nat) : A :=
  {a with x := cut b.x, y := cut b.y,z := cut b.z,k := k}
def absq (a : I) := times a a
def den (ch : Bool) (x : I) :=
  if ch then byNat (minus (scalar q) x) 2 else minus (scalar (q^2)) (absq x)
def numerator (ch : Bool) (x y z : I) :=
  if ch then minus (minus (plus (scalar q) y) x) z
  else minus (byNat y 262144) (times x z)
def rad (ch : Bool) (b : B) : I :=
  if ch then
    byNat (minus (times (den true b.x) (den true b.y))
      (absq (minus (minus (plus (scalar q) b.z) b.x) b.y))) (2^36)
  else minus (times (den false b.x) (den false b.y))
     (absq (minus (byNat b.z 262144) (times b.x b.y)))
def lowh : Int := 1830032581774994518407
def empty (b : B) : Bool :=
  decide ((rad false b).h * D < lowh * (rad true b).l)
def quot (x y : I) : I :=
  let d := if 0 ≤ x.l then y.h else y.l
  let e := if 0 ≤ x.h then y.l else y.h
  ⟨x.l/d, -((-x.h)/e)⟩
def rtest (r g : I) := decide
  (0 < g.l ∧ 0 ≤ r.l ∧ 0 ≤ r.h ∧ r.l^2 * g.h ≤ q^6 ∧ q^6 ≤ r.h^2 * g.l)
def gx (ch : Bool) (r x y z : I) :=
  quot (times (numerator ch x y z) r) (den ch x)
def sec (n : Nat) (x : I) (c : Int) : I :=
  match n with
  | 0 => scalar 1
  | k+1 => plus (scalar (c^(k+1))) (times x (sec k x c))
def ca (p j d : Nat) := scalar (coef p j * q^d)
end Box725
#print axioms Box725.rad

