import RCode
namespace Square725
open PCode PCode.E Box725 Anchor725 Wide Refined725
set_option maxHeartbeats 16000000
abbrev Atom := Nat × Nat × Nat × Int
abbrev Hint := Nat × List (List Atom) × List (List Atom)
def line (u : E) (k i : Nat) := mul (pow (sub u (const 1)) i) (pow (one u) (k-i))
def form (n : Nat) : List Atom → E
  | [] => const 0
  | (p,r,t,c)::bs => add (cn c (mul3 (line x n p) (line y n r) (line z n t))) (form n bs)
def gram (n : Nat) : List (List Atom) → E
  | [] => const 0
  | a::as0 => add (sq (form n a)) (gram n as0)
def factor (L : Nat) (s : Hint) :=
  cn (100 * (L:Int)^2) (High725.lift (const 1) (2*s.1) (2*s.1))
def shifted (F : E) (s : Hint) := High725.lift F (21-2*s.1) (22-2*s.1)
def debit (m h t d G w : E) (s : Hint) :=
  let p := mul (mul (cn Anchor725.D (sq w)) m) (gram s.1 s.2.1)
  let q0 := mul (cn 2 G) (gram s.1 s.2.2)
  cn (1000000*Sine725.K) (mul3 (add p q0) (rd m h) (tden t d))
def checks (t d m h N G A w : E) (b e L : Nat) (s : Hint) :=
  Wide.ok (add (cn 1000 t) (cn b d)) && Wide.ok (sub (cn 3 d) (cn 2 t)) &&
  High725.test 42 37 16 (shifted (sub (mul (factor L s) (rp t d m h N G A w e)) (debit m h t d G w s)) s)
def model (ch up : Bool) (X Y Z u v w t d : E) (b e L : Nat) (s0 : Hint) :=
  let A := mul3 u v w
  let xx := mul3 X v w
  let yy := mul3 Y u w
  let zz := mul3 Z u v
  let xy := mul3 X Y w
  let a := mul (side ch X u) (sq v)
  let c := mul (side ch Y v) (sq u)
  let n := if ch then sub (add A zz) (add xx yy) else sub zz xy
  checks t d (add a c) (sub a c) (signE up n) (gap A xx yy zz xy) A w b e L s0
def onbox (p : Nat) (ch up : Bool) (fee : Int) (X Y Z a b c : E) (j e L : Nat) (s0 : Hint) :=
  let r := pack p X Y Z a b c
  let D := denom a b c
  let t := add (signE up (sub (cn 15707960 D) (cn 10000000 r))) (cn fee D)
  model ch up X Y Z (cn q a) (cn q b) (cn q c) t (cn 10000000 D) j e L s0
def check (a : Anchor725.A) (s : PFrame.Domain) (f : B) (j e L : Nat) (s0 : Hint) :=
  decide (0 < L) && PFrame.sideOK s.x f.x && PFrame.sideOK s.y f.y && PFrame.sideOK s.z f.z &&
  widths f.x && widths f.y && widths f.z && Sine725.accepted j e &&
  onbox a.poly (a.mode == 2) (a.mode == 1) a.fee
    (lin f.x x) (lin f.y y) (lin f.z z) (one x) (one y) (one z) j e L s0
end Square725
