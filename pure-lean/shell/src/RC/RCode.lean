import JCode
namespace Refined725
open PCode PCode.E Box725 Anchor725 Wide
set_option maxHeartbeats 16000000
abbrev Data := X725.Data
def rq (m h : E) := sub (cn 1176 (sq m)) (cn 625 (sq h))
def rn (m h : E) := add (sq (rq m h)) (cn (1175^2) (mul (sq m) (sub (sq m) (sq h))))
def rd (m h : E) := cn 2350 (mul m (rq m h))
def rp (t d m h N _G A w : E) (ell : Nat) :=
  let W := cn Anchor725.D (Wide.sq w)
  let r := add (cn (2000000*Anchor725.D) (mul N A)) (cn 2 (mul W m))
  sub (cn 1000000 (mul3 W (rn m h) (Sine725.adjusted t d ell))) (cn Sine725.K (mul3 r (rd m h) (tden t d)))
def feeG (M H T d : E) (s : Data) :=
  mul3 (cn (2*10000000*q^8) (X725.term s)) (rd M H) (add (cn 60 (sq d)) (cn 3 (sq T)))
def checks (t d m h N G A w : E) (b e L : Nat) (s : Data) :=
  Wide.ok (add (cn 1000 t) (cn b d)) && Wide.ok (sub (cn 3 d) (cn 2 t)) &&
  High725.higher (sub (cn L (rp t d m h N G A w e)) (mul G (feeG m h t d s))) .m3
def model (ch up : Bool) (X Y Z u v w t d : E) (b e L : Nat) (s0 : Data) :=
  let A := mul3 u v w
  let xx := mul3 X v w
  let yy := mul3 Y u w
  let zz := mul3 Z u v
  let xy := mul3 X Y w
  let a := mul (side ch X u) (sq v)
  let c := mul (side ch Y v) (sq u)
  let n := if ch then sub (add A zz) (add xx yy) else sub zz xy
  checks t d (add a c) (sub a c) (signE up n) (gap A xx yy zz xy) A w b e L s0
def onbox (p : Nat) (ch up : Bool) (fee : Int) (X Y Z a b c : E) (j e L : Nat) (s0 : Data) :=
  let r := pack p X Y Z a b c
  let D := denom a b c
  let t := add (signE up (sub (cn 15707960 D) (cn 10000000 r))) (cn fee D)
  model ch up X Y Z (cn q a) (cn q b) (cn q c) t (cn 10000000 D) j e L s0
def check (a : Anchor725.A) (s : PFrame.Domain) (f : B) (j e L : Nat) (s0 : Data) :=
  decide (0 < L) && PFrame.sideOK s.x f.x && PFrame.sideOK s.y f.y && PFrame.sideOK s.z f.z &&
  widths f.x && widths f.y && widths f.z && Sine725.accepted j e &&
  onbox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L s0
end Refined725
