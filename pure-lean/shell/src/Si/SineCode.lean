import MCode
namespace Sine725
open PCode PCode.E Box725 Anchor725 Wide
abbrev Data := X725.Data
def K : Nat := 86*16^5
def accepted (j ell : Nat) := decide (j ≤ 1500 ∧ j ≤ ell*100)
def adjusted (t d : E) (ell : Nat) := add (cn K (tnum t d))
  (cn ((ell:Int)^4) (mul (Wide.sq t) (sub (cn 80 t) (cn (4*(ell:Int)) d))))
def pay (t d m h N _G A w : E) (ell : Nat) :=
  let W := cn Anchor725.D (Wide.sq w)
  let r := add (cn (2000000*Anchor725.D) (mul N A)) (cn 51 (mul W m))
  sub (cn 1000000 (mul3 W (snum m h) (adjusted t d ell))) (cn K (mul3 r (sden m h) (tden t d)))
def checks (t d m h N G A w : E) (b e L : Nat) (s : Data) (far : Bool) :=
  Wide.ok (add (cn 1000 t) (cn b d)) && Wide.ok (sub (cn 3 d) (cn 2 t)) &&
  Mix725.higher (sub (cn L (pay t d m h N G A w e)) (mul G (X725.feeTerm m h t d s))) far
def model (ch up : Bool) (X Y Z u v w t d : E) (b e L : Nat) (s0 : Data) (far : Bool) :=
  let A := mul3 u v w
  let xx := mul3 X v w
  let yy := mul3 Y u w
  let zz := mul3 Z u v
  let xy := mul3 X Y w
  let a := mul (side ch X u) (sq v)
  let c := mul (side ch Y v) (sq u)
  let n := if ch then sub (add A zz) (add xx yy) else sub zz xy
  checks t d (add a c) (sub a c) (signE up n) (gap A xx yy zz xy) A w b e L s0 far
def onbox (p : Nat) (ch up : Bool) (fee : Int) (X Y Z a b c : E) (j e L : Nat) (s0 : Data) (far : Bool) :=
  let r := pack p X Y Z a b c
  let D := denom a b c
  let t := add (signE up (sub (cn 15707960 D) (cn 10000000 r))) (cn fee D)
  model ch up X Y Z (cn q a) (cn q b) (cn q c) t (cn 10000000 D) j e L s0 far
def check (a : Anchor725.A) (s : PFrame.Domain) (f : B) (j e L : Nat) (s0 : Data) (far : Bool) :=
  decide (0 < L) && PFrame.sideOK s.x f.x && PFrame.sideOK s.y f.y && PFrame.sideOK s.z f.z &&
  widths f.x && widths f.y && widths f.z && accepted j e &&
  onbox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L s0 far
end Sine725
