import PairModelMass
import PairModelBridgeT

/-! D→T shared power transfer.  The temporary variables 0..33 denote
ν₀..ν₃₃.  The remaining variables denote ordered triple moments, after
sorting their three Chebyshev indices.  In particular slots 34..50
are the 17 single-edge moments that survive sorting and must be
eliminated on the reciprocal curve; they are not residual slack. -/
namespace Thomson.Radix.Mixed
open Thomson.PairModel.Layout Thomson.Radix.Collection.B6
abbrev Key := Nat × Nat × Nat

def asc (a b c : Nat) : Key :=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

def tag (a b c : Nat) : Nat :=
  let t := asc a b c
  34 + (t.1 * 17 + t.2.1)*17 + t.2.2

def lift (x y z : Vec) : Vec :=
  x.flatMap fun a => y.flatMap fun b => z.map fun c =>
    (tag a.1 b.1 c.1, a.2*b.2*c.2)

def next (x : Vec) : Vec :=
  x.flatMap fun a => scale a.2 (Curve.products a.1 1)

def tripD (i : Nat) : Key :=
  if i ≤ 17 then (i-1,0,0)
  else if i ≤ 221 then (atSlot orbit3 (i-18) 0,atSlot orbit3 (i-18) 1,atSlot orbit3 (i-18) 2)
  else (atSlot orbit4 (i-222) 0,atSlot orbit4 (i-222) 1,atSlot orbit4 (i-222) 3)

def tripT (i : Nat) : Key :=
  (atSlot triple24 (i-1) 0,atSlot triple24 (i-1) 1,atSlot triple24 (i-1) 2)

def allow (a : Key) : Bool := a.1+a.2.1+a.2.2 ≤ 16

def canD (i : Nat) : Bool :=
  if 3900 < i then i ≤ 3934
  else 0 < i && allow (tripD i) && (i ≤ 221 ||
    (atSlot orbit4 (i-222) 2 == 0 && atSlot orbit4 (i-222) 4 == 0 && atSlot orbit4 (i-222) 5 == 0))

def canT (i : Nat) : Bool :=
  if 550 < i then i ≤ 583
  else if i = 0 then true else allow (tripT i)

def sendD (M : Nat → Vec) (i : Nat) : Vec :=
  if 3900 < i then [(3934-i,(2:Int)^16)]
  else
    let a := tripD i
    scale ((2^(16-(a.1+a.2.1+a.2.2)):Nat):Int) (lift (M a.1) (M a.2.1) (M a.2.2))

def sendT (i : Nat) : Nat :=
  if 550 < i then (if i=551 then 0 else i-550)
  else if i=0 then 34 else tag (tripT i).1 (tripT i).2.1 (tripT i).2.2

def push (m : Nat → Vec) (v : Vec) := v.flatMap fun a => scale a.2 (m a.1)
def left (M : Nat → Vec) := push (sendD M) shared_d.2
def right := shared_t.2.map fun a => (sendT a.1,a.2)
def joined (M : Nat → Vec) :=
  scale shared_t.1 (left M) ++ scale ((2:Int)^16*shared_d.1) right

def toNu (C : Nat → Vec) (k : Nat) : Vec :=
  if k < 34 then [(k,(8:Int)^16)]
  else scale ((8^(16-(k-34)):Nat):Int) (C (k-34))

def follow (v w : Vec) := scale 2 (Curve.step v) ++ scale (-64) w
end Thomson.Radix.Mixed
