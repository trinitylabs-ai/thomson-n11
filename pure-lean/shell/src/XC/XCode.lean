import WCode
namespace X725
open PCode PCode.E Box725 Anchor725 Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
abbrev Data := List (Nat × Nat × Nat × Nat)
def term : Data → E
  | [] => const 0
  | (i,j,k,n)::s => add (cn n (mul3 (pow x i) (pow y j) (pow z k))) (term s)
def feeTerm (M H T d : E) (s : Data) :=
  mul3 (cn (2*10000000*q^8) (term s)) (sden M H) (add (cn 60 (sq d)) (cn 3 (sq T)))
def checks (t d m h N G A w : E) (b e L : Nat) (s : Data) :=
  Wide.ok (add (cn 1000 t) (cn b d)) && Wide.ok (sub (cn 3 d) (cn 2 t)) &&
  Wide.ok (sub (cn L (core t d m h N G A w e 0)) (mul G (feeTerm m h t d s)))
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
  widths f.x && widths f.y && widths f.z && bounds j e &&
  onbox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L s0
end X725
