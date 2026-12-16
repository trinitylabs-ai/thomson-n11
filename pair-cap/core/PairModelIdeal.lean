import PairModelLayout
import PairModelBridgeD
/-! A signed determinant polynomial with arbitrary monomial multipliers.
The hints on each term mean "after these adjacent swaps the monomial
has this quartet slot". All six exponents are checked, with no modular
reduction of sums or slot overflow into a neighbouring column. -/
namespace Thomson.Radix.Ideal
open Thomson.PairModel.Layout Thomson.Radix.Collection
abbrev Powers := Nat × Nat × Nat × Nat × Nat × Nat

def rep (j : Nat) : Powers :=
  (atSlot orbit4 j 0, atSlot orbit4 j 1, atSlot orbit4 j 2,
   atSlot orbit4 j 3, atSlot orbit4 j 4, atSlot orbit4 j 5)
def times (a b : Powers) : Powers :=
  let (x,y,z,u,v,t) := a
  let (i,j,k,s,d,r) := b
  (x+i,y+j,z+k,u+s,v+d,t+r)
def rotate (j : Nat) (v : Powers) : Powers :=
  let (a,b,c,d,e,f) := v
  if j = 1 then (a,d,e,b,c,f)
  else if j = 2 then (b,a,c,d,f,e)
  else if j = 3 then (a,c,b,e,d,f)
  else v
def spin : Nat → Nat → Powers → Powers
  | 0,_,v => v
  | n+1,a,v => if a = 0 then v else spin n (a/4) (rotate (a%4) v)
def valid (k : Powers) (w : Nat) : Bool :=
  w%4096 < 3679 && (spin 6 (w/4096) k == rep (w%4096))

abbrev Job := Nat × Int × Nat
abbrev Delta := Nat × Int × Powers
def hint (w n : Nat) := (w >>> (24*n)) % (2^24)
def checked (j : Job) (t : Delta) : Bool :=
  valid (times (rep j.1) t.2.2) (hint j.2.2 t.1)
def term (j : Job) (t : Delta) : Nat × Int :=
  (222 + hint j.2.2 t.1 % 4096, j.2.1 * t.2.1)

def sorted : Nat → Vec → Vec
  | 0,v => v
  | n+1,v => if v.length < 2 then v else
    let m := v.length / 2
    join 8192 (sorted n (v.take m)) (sorted n (v.drop m))
def pattern : List Delta := [
  (0,1,(0,0,0,0,0,0)),
  (1,-1,(0,0,0,0,0,2)),
  (2,-1,(0,0,0,2,0,0)),
  (3,2,(0,0,0,1,1,1)),
  (4,-1,(0,0,0,0,2,0)),
  (5,-1,(2,0,0,0,0,0)),
  (6,1,(2,0,0,0,0,2)),
  (7,2,(1,1,0,1,0,0)),
  (8,-2,(1,0,1,1,0,1)),
  (9,-2,(1,1,0,0,1,1)),
  (10,2,(1,0,1,0,1,0)),
  (11,-1,(0,2,0,0,0,0)),
  (12,2,(0,1,1,0,0,1)),
  (13,1,(0,2,0,0,2,0)),
  (14,-2,(0,1,1,1,1,0)),
  (15,-1,(0,0,2,0,0,0)),
  (16,1,(0,0,2,2,0,0))]

def rows (js : List Job) := js.flatMap fun j => pattern.map (term j)
def validRows (js : List Job) : Bool := js.all (fun j => pattern.all (checked j))
end Thomson.Radix.Ideal
