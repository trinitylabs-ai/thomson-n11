import TensorCoin
import SignedFitInt
import NeighborData
import CombinedInteger
namespace Thomson.FixedRows.B6.Coin
open GridPoly MarkedChord
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
structure Atom where
  f : Form
  g : Form
  k : Nat
structure Entry where
  reg : Form
  inv : Form
  terms : List Atom

def flatten : List Entry → Entry
  | [] => ⟨C 0,C 0,[]⟩
  | x::xs => let v := flatten xs
             ⟨plus x.reg v.reg,plus x.inv v.inv,x.terms ++ v.terms⟩

def t := X 1
def one := C 1
def sine (q b c : Form) : Entry :=
  let m := minus one (sq t)
  let a := prod (C 990) c
  let tq := prod q t
  ⟨prod c (prod (minus (prod (C 1100) (sq b)) (prod (C 110) (sq q))) m), C 0,
    [⟨prod (neg a) q,q,1⟩,⟨prod a tq,tq,0⟩]⟩
def arm10 := sine (atFrac Combined.cs10 Combined.den10 t) Combined.eps10 Combined.price10
def arm11 := sine (atFrac Combined.cs11 Combined.den11 t) Combined.eps11 Combined.price11

def unitCheb (k : Nat) := Bank.basic (List.replicate k 0 ++ [1]) 1
def q3F := atFrac SignedFit.cs3 SignedFit.den3 t
def q1F := atFrac SignedFit.cs1 SignedFit.den1 t

def signedArm (k : Nat) (l r : Form) : Entry :=
  let g := unitCheb k
  let a := prod (minus l r) g
  let b := prod (C 9) a
  ⟨prod (prod (C 9) SignedFit.eps3) (plus l r),
   prod a (prod (C 1 2) (plus one t)),[⟨b,q3F,1⟩,⟨neg (prod b t),prod q3F t,0⟩]⟩

def eta := C 7 500
def centra (l r : Form) : Entry :=
  let w := minus l r
  let y := prod (C 1 2) (plus eta (prod (C 500 7) (plus (C 11) (prod (C 110) t))))
  ⟨plus (prod (plus l r) (prod SignedFit.eps1 y)) (prod w (prod q1F (plus one t))),
    C 0,[⟨prod (prod (C 9) w) q1F,t,0⟩]⟩

def tune : Neighbor.Test → Form
  | .constant => one
  | .near => sq (prod (C 1 2) (plus one t))
  | .far => sq (prod (C 1 2) (minus one t))

def neighbor (c : Neighbor.Cut) : Entry :=
  let d := C (50*c.den) (29*c.den-50*c.lo)
  let scale := prod (C 50 79) (plus one t)
  let h := prod (prod d (minus t (C c.lo c.den))) (sq (sq (sq scale)))
  let b := prod (C c.n c.d) (tune c.which)
  ⟨prod b (minus (C c.count) h), C 0,[⟨neg (prod (C 9) b),h,0⟩]⟩

def leftW (a b k : Nat) := minus (C a b) (C k 100000000)
def lowLeg (a : Form) (p : Form) := prod a (plus (C 1 10) p)
def leftover := plus (lowLeg (leftW Neighbor.num1 Neighbor.den1 409) t)
    (plus (lowLeg (leftW Neighbor.num2 Neighbor.den2 630)
      (atFrac [-1,0,3] 2 t)) (lowLeg (leftW Neighbor.num3 Neighbor.den3 268)
      (atFrac [0,-3,0,5] 2 t)))

def leg : Entry := ⟨minus leftover (atFrac Combined.coeff Combined.divisor t),C 0,[]⟩

structure Code where
  a : Poly
  u : Nat
  b : Poly
  v : Nat
  k : Nat

def toPart (s : Code) : Part := ⟨1,s.u*s.v,s.a,s.b,s.k⟩
def checks (s : Code) (r : Atom) :=
  decide (0 < s.u ∧ 0 < s.v ∧ s.k = r.k) && fits (toPart s) &&
    Bank.zero (minus (Bank.basic s.a s.u) r.f) &&
    Bank.zero (minus (Bank.basic s.b s.v) r.g)
def matchAll : List Code → List Atom → Bool
  | [],[] => true
  | x::xs,y::ys => checks x y && matchAll xs ys
  | _,_ => false

end Thomson.FixedRows.B6.Coin
