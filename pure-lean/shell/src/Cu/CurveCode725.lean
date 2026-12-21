import SquareCode725
namespace Curve725
open PCode PCode.E Box725 Anchor725 Wide Refined725 Square725
set_option maxHeartbeats 16000000
def numerC (t d : E) := mul t (sub (cn 10000329 (sq d)) (cn 1142474 (sq t)))
def denomC (t d : E) := mul d (add (cn 10000000 (sq d)) (cn 526599 (sq t)))
def rpC (t d m h N _G A w : E) (_ell : Nat) :=
  let W := cn Anchor725.D (Wide.sq w)
  let r := add (cn (2000000*Anchor725.D) (mul N A)) (cn 7 (mul W m))
  sub (cn 1000000 (mul3 W (rn m h) (numerC t d))) (mul3 r (rd m h) (denomC t d))
def curveDebit (m h t d G w : E) (s : Hint) :=
  let p := mul (mul (cn Anchor725.D (sq w)) m) (gram s.1 s.2.1)
  let q0 := mul (cn 2 G) (gram s.1 s.2.2)
  cn (1000000) (mul3 (add p q0) (rd m h) (denomC t d))
def curveChecks (t d m h N G A w : E) (b e L : Nat) (s : Hint) :=
  Wide.ok (add (cn 20 t) (cn 21 d)) && Wide.ok (sub (cn 21 d) (cn 20 t)) &&
  High725.test 42 37 16 (shifted (sub (mul (factor L s) (rpC t d m h N G A w e)) (curveDebit m h t d G w s)) s)
def curveModel (ch up : Bool) (X Y Z u v w t d : E) (b e L : Nat) (s0 : Hint) :=
  let A := mul3 u v w
  let xx := mul3 X v w
  let yy := mul3 Y u w
  let zz := mul3 Z u v
  let xy := mul3 X Y w
  let a := mul (side ch X u) (sq v)
  let c := mul (side ch Y v) (sq u)
  let n := if ch then sub (add A zz) (add xx yy) else sub zz xy
  curveChecks t d (add a c) (sub a c) (signE up n) (gap A xx yy zz xy) A w b e L s0
def curveBox (p : Nat) (ch up : Bool) (fee : Int) (X Y Z a b c : E) (j e L : Nat) (s0 : Hint) :=
  let r := pack p X Y Z a b c
  let D := denom a b c
  let t := add (signE up (sub (cn 15707960 D) (cn 10000000 r))) (cn fee D)
  curveModel ch up X Y Z (cn q a) (cn q b) (cn q c) t (cn 10000000 D) j e L s0
def check (a : Anchor725.A) (s : PFrame.Domain) (f : B) (j e L : Nat) (s0 : Hint) :=
  decide (0 < L) && PFrame.sideOK s.x f.x && PFrame.sideOK s.y f.y && PFrame.sideOK s.z f.z &&
  widths f.x && widths f.y && widths f.z && Sine725.accepted j e &&
  curveBox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L s0
end Curve725
