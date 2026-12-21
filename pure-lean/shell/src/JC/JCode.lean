import SineCode
namespace High725
open PCode PCode.E Box725 Anchor725 Wide
set_option maxHeartbeats 16000000
def bits : Nat := 1152
def mask : Nat → Nat
  | 0 => 2^(bits-1)
  | j+1 => let m := mask j; Nat.add m (Nat.shiftLeft m (bits * (2^j)))
def pass (p : Int) : Bool :=
  let m := mask 13
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
def test (r s cap : Nat) (e : E) :=
  decide (deg 0 e < r ∧ deg 1 e < r ∧ deg 2 e < s ∧ mass e < 2^1151) &&
  let m := High725.mask cap
  let p := PCode.evInt (2^1152) (2^(1152*r)) (2^(1152*(r*r))) e
  Nat.beq (Nat.land (Int.toNat (p + Int.ofNat m)) m) m
def lift (e : E) (a b : Nat) :=
  mul (mul (mul e (pow (one x) a)) (pow (one y) a)) (pow (one z) b)
inductive Mode where
  | m0 | m1 | m2 | m3
def higher (e : E) : Mode → Bool
  | .m0 => test 21 18 13 (lift e 0 3)
  | .m1 => test 23 15 13 (lift e 2 0)
  | .m2 => test 25 21 14 (lift e 4 6)
  | .m3 => test 42 37 16 (lift e 21 22)
abbrev Data := X725.Data
def checks (t d m h N G A w : E) (b e L : Nat) (s : Data) :=
  Wide.ok (add (cn 1000 t) (cn b d)) && Wide.ok (sub (cn 3 d) (cn 2 t)) &&
  High725.higher (sub (cn L (Sine725.pay t d m h N G A w e)) (mul G (X725.feeTerm m h t d s))) .m3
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
end High725
