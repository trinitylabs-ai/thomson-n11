import PFrame
namespace Wide
open PCode PCode.E Box725 Anchor725
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def bits : Nat := 1024
def mask : Nat → Nat
  | 0 => 2^(bits-1)
  | j+1 => let m := mask j; Nat.add m (Nat.shiftLeft m (bits * (2^j)))
def pass (p : Int) : Bool :=
  let m := mask 13
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
def ok (e : E) : Bool :=
  decide (deg 0 e < 21 ∧ deg 1 e < 21 ∧ deg 2 e < 15 ∧ mass e < 2^1023) &&
  pass (evInt (2^1024) (2^21504) (2^451584) e)
def sq (a : E) := mul a a
def cn (n : Int) (a : E) := mul (const n) a
def signE (up : Bool) (a : E) := if up then cn (-1) a else a
def side (ch : Bool) (a b : E) :=
  if ch then cn 2 (mul (sub b a) b) else sub (sq b) (sq a)
def gap (A X Y Z XY : E) :=
  let h := sub (add A Z) (add X Y)
  let l := sub (add (sq A) (cn 2 (mul XY Z))) (add (sq X) (add (sq Y) (sq Z)))
  let r := sub (cn 4 (mul (sub A X) (sub A Y))) (sq h)
  sub (cn Anchor725.D l) (cn Box725.lowh r)
def tnum (t d : E) := mul t (sub (cn 60 (sq d)) (cn 7 (sq t)))
def tden (t d : E) := mul d (add (cn 60 (sq d)) (cn 3 (sq t)))
def un (m h : E) := sub (cn 2 (sq m)) (sq h)
def snum (m h : E) := add (sq (un m h)) (cn 4 (mul (sq m) (sub (sq m) (sq h))))
def sden (m h : E) := cn 4 (mul m (un m h))
def core (t d m h N G A w : E) (e L : Nat) :=
  let W := cn Anchor725.D (sq w)
  let r := add (add (cn (2000000*Anchor725.D) (mul N A)) (cn e (mul W m))) (cn (2*(L:Int)) G)
  sub (cn 1000000 (mul3 W (snum m h) (tnum t d))) (mul3 r (sden m h) (tden t d))
def checks (t d m h N G A w : E) (b e L : Nat) :=
  ok (add (cn 1000 t) (cn b d)) && ok (sub (cn 3 d) (cn 2 t)) &&
  ok (core t d m h N G A w e L)
def model (ch up : Bool) (X Y Z u v w t d : E) (b e L : Nat) :=
  let A := mul3 u v w
  let xx := mul3 X v w
  let yy := mul3 Y u w
  let zz := mul3 Z u v
  let xy := mul3 X Y w
  let a := mul (side ch X u) (sq v)
  let c := mul (side ch Y v) (sq u)
  let n := if ch then sub (add A zz) (add xx yy) else sub zz xy
  checks t d (add a c) (sub a c) (signE up n) (gap A xx yy zz xy) A w b e L
def onbox (p : Nat) (ch up : Bool) (fee : Int) (X Y Z a b c : E) (j e L : Nat) :=
  let r := pack p X Y Z a b c
  let D := denom a b c
  let t := add (signE up (sub (cn 15707960 D) (cn 10000000 r))) (cn fee D)
  model ch up X Y Z (cn q a) (cn q b) (cn q c) t (cn 10000000 D) j e L
def widths (t : I) := decide (-2251*q ≤ 10000*t.l ∧ 1000*t.h ≤ 567*q)
def bounds (j e : Nat) := decide (j ≤ 1500 ∧ (60*(2400*1000^7)+1000000*j^7 ≤ e*(2400*1000^7)))
def check (a : Anchor725.A) (s : PFrame.Domain) (f : B) (j e L : Nat) :=
  PFrame.sideOK s.x f.x && PFrame.sideOK s.y f.y && PFrame.sideOK s.z f.z &&
  widths f.x && widths f.y && widths f.z && bounds j e &&
  onbox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L
end Wide
