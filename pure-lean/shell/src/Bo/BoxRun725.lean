import BoxInt725
namespace Box725
open Anchor725
def m0 (a : A) (b : B) :=
  (plus (plus (plus (plus (plus (ca a.poly 15 3) (times (scalar a.z) (plus (ca a.poly 16 2) (times (scalar a.z) (plus (ca a.poly 17 1) (times (scalar a.z) (ca a.poly 18 0))))))) (times (scalar a.y) (plus (plus (ca a.poly 19 2) (times (scalar a.z) (plus (ca a.poly 20 1) (times (scalar a.z) (ca a.poly 21 0))))) (times (scalar a.y) (plus (plus (ca a.poly 22 1) (times (scalar a.z) (ca a.poly 23 0))) (times (scalar a.y) (ca a.poly 24 0))))))) (times (sec 1 b.x a.x) (plus (plus (ca a.poly 25 2) (times (scalar a.z) (plus (ca a.poly 26 1) (times (scalar a.z) (ca a.poly 27 0))))) (times (scalar a.y) (plus (plus (ca a.poly 28 1) (times (scalar a.z) (ca a.poly 29 0))) (times (scalar a.y) (ca a.poly 30 0))))))) (times (sec 2 b.x a.x) (plus (plus (ca a.poly 31 1) (times (scalar a.z) (ca a.poly 32 0))) (times (scalar a.y) (ca a.poly 33 0))))) (times (sec 3 b.x a.x) (ca a.poly 34 0)))
def m1 (a : A) (b : B) :=
  (plus (plus (plus (plus (plus (ca a.poly 5 3) (times (scalar a.z) (plus (ca a.poly 6 2) (times (scalar a.z) (plus (ca a.poly 7 1) (times (scalar a.z) (ca a.poly 8 0))))))) (times b.x (plus (plus (ca a.poly 19 2) (times (scalar a.z) (plus (ca a.poly 20 1) (times (scalar a.z) (ca a.poly 21 0))))) (times b.x (plus (plus (ca a.poly 28 1) (times (scalar a.z) (ca a.poly 29 0))) (times b.x (ca a.poly 33 0))))))) (times (sec 1 b.y a.y) (plus (plus (ca a.poly 9 2) (times (scalar a.z) (plus (ca a.poly 10 1) (times (scalar a.z) (ca a.poly 11 0))))) (times b.x (plus (plus (ca a.poly 22 1) (times (scalar a.z) (ca a.poly 23 0))) (times b.x (ca a.poly 30 0))))))) (times (sec 2 b.y a.y) (plus (plus (ca a.poly 12 1) (times (scalar a.z) (ca a.poly 13 0))) (times b.x (ca a.poly 24 0))))) (times (sec 3 b.y a.y) (ca a.poly 14 0)))
def m2 (a : A) (b : B) :=
  (plus (plus (plus (plus (plus (ca a.poly 1 3) (times b.y (plus (ca a.poly 6 2) (times b.y (plus (ca a.poly 10 1) (times b.y (ca a.poly 13 0))))))) (times b.x (plus (plus (ca a.poly 16 2) (times b.y (plus (ca a.poly 20 1) (times b.y (ca a.poly 23 0))))) (times b.x (plus (plus (ca a.poly 26 1) (times b.y (ca a.poly 29 0))) (times b.x (ca a.poly 32 0))))))) (times (sec 1 b.z a.z) (plus (plus (ca a.poly 2 2) (times b.y (plus (ca a.poly 7 1) (times b.y (ca a.poly 11 0))))) (times b.x (plus (plus (ca a.poly 17 1) (times b.y (ca a.poly 21 0))) (times b.x (ca a.poly 27 0))))))) (times (sec 2 b.z a.z) (plus (plus (ca a.poly 3 1) (times b.y (ca a.poly 8 0))) (times b.x (ca a.poly 18 0))))) (times (sec 3 b.z a.z) (ca a.poly 4 0)))
def gradient (a : A) (b : B) (r : I) : B :=
  let ch := a.mode == 2
  ⟨gx ch r b.x b.y b.z, gx ch r b.y b.x b.z, minus (scalar 0) r⟩
def term (g m x : I) (c : Int) :=
  times (minus (byNat g (2^108)) m) (minus x (scalar c))
def total (a : A) (b : B) (r : I) : I :=
  let g := gradient a b r
  plus (plus (term g.x (m0 a b) b.x a.x) (term g.y (m1 a b) b.y a.y))
    (term g.z (m2 a b) b.z a.z)
def charge (a : A) (b : B) (r : I) : Int :=
  let t := total a b r
  credit a + U * (if a.mode = 1 then -t.h else t.l)
def pay (a : A) (b : B) (r : I) : Bool :=
  let ch := a.mode == 2
  check a && rtest r (rad ch b) && decide (0 < (den ch b.x).l ∧ 0 < (den ch b.y).l) &&
    decide (0 ≤ charge a b r)
inductive T where
  | empty
  | tip (k l h : Nat)
  | x (left right : T)
  | y (left right : T)
  | z (left right : T)
def cover (a : A) (b : B) : T → Bool
  | .empty => empty b
  | .tip k l h => pay (mid a b k) b ⟨l,h⟩
  | .x L R => cover a {b with x:=halfL b.x} L && cover a {b with x:=halfH b.x} R
  | .y L R => cover a {b with y:=halfL b.y} L && cover a {b with y:=halfH b.y} R
  | .z L R => cover a {b with z:=halfL b.z} L && cover a {b with z:=halfH b.z} R
def run (a : A) (b : B) (t : T) :=
  valid b.x && valid b.y && valid b.z && cover a b t
end Box725
#print axioms Box725.cover
