import Packs
/- One signed digit per Bernstein coefficient. Slot i+16*j+256*k uses
640 bits. The mass bound is the sum of unsigned term sizes BEFORE cancellation.
The three degree checks are separate to prevent aliasing across axes. -/
namespace PCode
open Box725 Anchor725
inductive E where
  | const (c : Int)
  | x | y | z
  | add (a b : E)
  | mul (a b : E)
open E
def sub (a b : E) := add a (mul (const (-1)) b)
def pow (a : E) : Nat → E
  | 0 => const 1
  | n+1 => mul (pow a n) a
def mass : E → Nat
  | .const c => c.natAbs
  | .x | .y | .z => 1
  | .add a b => mass a + mass b
  | .mul a b => mass a * mass b
def deg (j : Nat) : E → Nat
  | .const _ => 0
  | .x => if j = 0 then 1 else 0
  | .y => if j = 1 then 1 else 0
  | .z => if j = 2 then 1 else 0
  | .add a b => max (deg j a) (deg j b)
  | .mul a b => deg j a + deg j b
def evInt (i j k : Int) : E → Int
  | .const c => c
  | .x => i
  | .y => j
  | .z => k
  | .add a b => evInt i j k a + evInt i j k b
  | .mul a b => evInt i j k a * evInt i j k b
def ok (e : E) : Bool :=
  decide (deg 0 e < 16 ∧ deg 1 e < 16 ∧ deg 2 e < 16 ∧ mass e < 2^639) &&
  Packs.pass (evInt (2^640) (2^10240) (2^163840) e)
def lin (s : I) (u : E) : E := add (const s.l) (mul (const (s.h + 1)) u)
def one (u : E) := add (const 1) u
def t (x y z a b c : E) (p n i j k : Nat) :=
  mul (mul (mul (const (coef p n * q^(4-i-j-k)))
    (mul (pow x i) (pow a (4-i)))) (mul (pow y j) (pow b (4-j)))) (mul (pow z k) (pow c (4-k)))
def pack (p : Nat) (x y z a b c : E) : E :=
  (add (add (add (add (add (t x y z a b c p 0 0 0 0)
    (t x y z a b c p 1 0 0 1))
    (add (t x y z a b c p 2 0 0 2)
    (t x y z a b c p 3 0 0 3)))
    (add (add (t x y z a b c p 4 0 0 4)
    (t x y z a b c p 5 0 1 0))
    (add (t x y z a b c p 6 0 1 1)
    (t x y z a b c p 7 0 1 2))))
    (add (add (add (t x y z a b c p 8 0 1 3)
    (t x y z a b c p 9 0 2 0))
    (add (t x y z a b c p 10 0 2 1)
    (t x y z a b c p 11 0 2 2)))
    (add (add (t x y z a b c p 12 0 3 0)
    (t x y z a b c p 13 0 3 1))
    (add (t x y z a b c p 14 0 4 0)
    (add (t x y z a b c p 15 1 0 0)
    (t x y z a b c p 16 1 0 1))))))
    (add (add (add (add (t x y z a b c p 17 1 0 2)
    (t x y z a b c p 18 1 0 3))
    (add (t x y z a b c p 19 1 1 0)
    (t x y z a b c p 20 1 1 1)))
    (add (add (t x y z a b c p 21 1 1 2)
    (t x y z a b c p 22 1 2 0))
    (add (t x y z a b c p 23 1 2 1)
    (add (t x y z a b c p 24 1 3 0)
    (t x y z a b c p 25 2 0 0)))))
    (add (add (add (t x y z a b c p 26 2 0 1)
    (t x y z a b c p 27 2 0 2))
    (add (t x y z a b c p 28 2 1 0)
    (t x y z a b c p 29 2 1 1)))
    (add (add (t x y z a b c p 30 2 2 0)
    (t x y z a b c p 31 3 0 0))
    (add (t x y z a b c p 32 3 0 1)
    (add (t x y z a b c p 33 3 1 0)
    (t x y z a b c p 34 4 0 0)))))))
def mul3 (x y z : E) := mul (mul x y) z
def cubic (v d : E) :=
  let m := mul (const 1000000) d
  let r := sub (mul (const 1047197) d) (mul (const 1000000) v)
  add (mul (sub (mul (const 2999994) (pow m 2)) (mul (const 1500000) (pow r 2))) m)
    (mul3 (sub (mul (const 6) (pow m 2)) (pow r 2)) r (const 866025))
def denom (a b c : E) := mul (const (q^8)) (pow (mul3 a b c) 4)
def base (x y a b : E) :=
  sub (mul3 (const (2499*q^2)) (pow a 2) (pow b 2))
    (mul (const 1250) (add (mul (pow x 2) (pow b 2)) (mul (pow y 2) (pow a 2))))
def pay (x y z a b c d v : E) :=
  let n := sub (mul (mul3 z (const q) a) b) (mul3 x y c)
  sub (mul3 (cubic v d) (base x y a b) c)
    (mul3 (mul3 (const 15000000000) (pow (mul (const 1000000) d) 3) n) a b)
def model (p : Nat) (x y z a b c : E) :=
  let v := pack p x y z a b c
  let d := denom a b c
  ok (sub (mul (const 4) v) (mul (const 3) d)) &&
  ok (sub (mul (const 3) d) (mul (const 2) v)) && ok (pay x y z a b c d v)
def check (p : Nat) (b : B) :=
  model p (lin b.x x) (lin b.y y) (lin b.z z) (one x) (one y) (one z)
end PCode
