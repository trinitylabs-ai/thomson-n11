import PairModelIdeal
namespace Thomson.Radix.Fan
open Thomson.PairModel.Layout Thomson.Radix.Ideal

def fromSlot (i : Nat) : Powers :=
  if i = 0 then (0,0,0,0,0,0)
  else if i ≤ 17 then (0,0,0,0,0,i-1)
  else if i ≤ 221 then
    (0,0,0,atSlot orbit3 (i-18) 0, atSlot orbit3 (i-18) 1, atSlot orbit3 (i-18) 2)
  else rep (i-222)

def test (t : Powers) (h : Nat) : Bool :=
  valid t h
def take (h j : Nat) := ((h >>> (24 * j)) % (2^24))
def rowPass (h : Nat) (t : Powers) :=
  let (a,b,c,d,e,f) := t
  test t (take h 0) &&
  test (0,0,0,0,0,a+c+d+f) (take h 1) &&
  test (0,0,0,0,0,a+b+e+f) (take h 2) &&
  test (0,0,0,a+b,c,e+f) (take h 3) &&
  test (0,0,0,a+c,b,d+f) (take h 4) &&
  test (0,0,0,a+d,e,c+f) (take h 5) &&
  test (0,0,0,a+e,d,b+f) (take h 6)
def pos (h j : Nat) := 222 + take h j % 4096
def emit (h : Nat) (t : Int) : Vec :=
  [(pos h 0,7920*t),(pos h 1,110*t),(pos h 2,110*t),
    (pos h 3,990*t),(pos h 4,990*t),(pos h 5,990*t),(pos h 6,990*t)]

def reduceHint (w : List Nat) (j : Nat) : Nat :=
  if j < 222 then w.getD j 0 else j-222
def check (w : List Nat) (j : Nat) : Bool :=
  j ≤ 3900 && (if j < 222 then valid (fromSlot j) (reduceHint w j) else true)
def lower (w : List Nat) (xs : Vec) : Vec :=
  xs.map fun (i,n) => (222 + reduceHint w i % 4096,n)
end Thomson.Radix.Fan
