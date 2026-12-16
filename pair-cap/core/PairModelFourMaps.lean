import PairModelFour

/-! Power to Chebyshev conversion on three independent axes,
then the repeated-label projection.  Axis order encoded by
the literal natural 0,1,2,3, with 3 as the projection step.
The input to a step can be built from adjacent chunks. -/
namespace Thomson.Radix.Four
open Collection Mixed
def ea (i : Nat) := i/16%16
def eb (i : Nat) := i%16
def ec (i : Nat) := i/256
def arg (axis i : Nat) := if axis=0 then ea i else if axis=1 then eb i else ec i
def slot (axis i n : Nat) :=
  if axis=0 then 16*n+eb i+256*ec i
  else if axis=1 then 16*ea i+n+256*ec i
  else 16*ea i+eb i+256*n

def good (i : Nat) : Bool := decide (ea i ≤ 12 ∧ eb i ≤ 12 ∧ ec i ≤ 12)
def table (axis i : Nat) : Vec :=
  let n := arg axis i
  (powers n).map fun p => (slot axis i p.1, p.2*((2^(12-n):Nat):Int))

def tag24 (a b c : Nat) := let (x,y,z) := asc a b c; (13*x+y)*25+z
def tr24 (i : Nat) : Key := (i/325,i/25%13,i%25)
def again (a b : Nat) : Vec :=
  [(a+b,10),(if b ≤ a then a-b else b-a,10)]
def collapse (i : Nat) : Vec :=
  let a := ea i; let b := eb i; let c := ec i
  [(tag24 a b c,180),(0,2)] ++ again a b ++ again b c ++ again a c

def current (axis : Nat) := if axis=3 then collapse else table axis

def link (axis : Nat) (u v : Vec) : Prop :=
  u.all (fun t => good t.1) = true ∧
    Ideal.agrees (Ideal.sorted 12 (push (current axis) u)) v
instance (axis : Nat) (u v : Vec) : Decidable (link axis u v) := by
  unfold link; infer_instance

inductive Done (axis : Nat) : Vec → Vec → Prop where
  | node {u v : Vec} : link axis u v → Done axis u v
  | append {u v w x y : Vec} :
      Done axis u v → Done axis w x → Ideal.agrees (plus v x) y → Done axis (u ++ w) y
  | start {u v w : Vec} : Done axis u v → Ideal.agrees u w → Done axis w v

def family (x y : Vec) : Prop :=
  ∃ u v w, Done 0 x u ∧ Done 1 u v ∧ Done 2 v w ∧ Done 3 w y
end Thomson.Radix.Four
